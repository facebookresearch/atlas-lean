/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumEdgeBicliqueDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# MAXIMUM EDGE BICLIQUE belongs to NP

A certificate for an instance `(p, q, E, K)` is a triple `(A, B, S)` where `A : List ℕ` lists the
biclique's vertices in `V₁`, `B : List ℕ` lists its vertices in `V₂`, and `S : List (ℕ × ℕ)` lists
distinct pairs in `A × B`. The check `check i (A, B, S)` verifies that `i` is well formed (`E` has
no duplicate pairs, every edge `(a, b) ∈ E` satisfies `a < p` and `b < q`, and `0 < K`), that every
pair `(a, b) ∈ A × B` belongs to `E`, that `S` has no duplicate pairs, that every `(a, b) ∈ S` has
`a ∈ A` and `b ∈ B`, and that `K ≤ S.length`. Vertices and bounds are only compared, never
enumerated, so the certificate length stays bounded by a polynomial in the input length even when
`p`, `q` and `K` are large in binary.

The verifier on raw bit strings reuses the frame-loop combinators of
`Cslib.Complexity.PolynomialEncoding.FrameLoop` together with a single bounded-iteration pass
(`nodupPairRaw`) to check pairwise distinctness of decoded `ℕ × ℕ` lists.

## References

* [N. Gillis and F. Glineur, *Nonnegative Factorization and The Maximum Edge Biclique Problem*
  (§3.1)][gillis2008nonnegative] (decision problem as stated in
  `CSLibExt.Complexity.NPComplete.MaximumEdgeBicliqueDefs`).
* R. Peeters, *The maximum edge biclique problem is NP-complete*, Discrete Applied Mathematics
  131(3) (2003), 651-654, doi:10.1016/S0166-218X(03)00333-0 (not read; unverified).

The polynomial-time verifier and NP membership proof are derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumEdgeBiclique

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- A certificate: vertex lists `A` and `B` for the two sides and a list `S` of distinct edges in
`A × B`. -/
private abbrev Certificate := List ℕ × List ℕ × List (ℕ × ℕ)

/-- An edge `(a, b)` lies within the side sizes `p` and `q`. -/
private def edgeInRange (p q : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < p) && decide (e.2 < q)

/-- Decidable pairwise distinctness on a list of `ℕ × ℕ`. -/
private def pairNodup : List (ℕ × ℕ) → Bool
  | [] => true
  | e :: es => !(es.any fun e' => decide (e.1 = e'.1) && decide (e.2 = e'.2)) && pairNodup es

private theorem pairNodup_eq_true_iff (es : List (ℕ × ℕ)) : pairNodup es = true ↔ es.Nodup := by
  induction es with
  | nil => simp [pairNodup]
  | cons e es ih =>
    simp only [pairNodup, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      decide_eq_true_eq, ih, List.nodup_cons]
    constructor
    · rintro ⟨hmem, hnd⟩
      exact ⟨fun he => hmem e he ⟨rfl, rfl⟩, hnd⟩
    · rintro ⟨hmem, hnd⟩
      refine ⟨fun e' he' h => hmem ?_, hnd⟩
      rcases e with ⟨a, b⟩
      rcases e' with ⟨c, d⟩
      simp only at h
      rwa [h.1, h.2]

/-- The check of a certificate `(A, B, S)` against a decoded instance `(p, q, E, K)`. -/
private def check (i : MaximumEdgeBicliqueInstance) (c : Certificate) : Bool :=
  pairNodup i.2.2.1 &&
  i.2.2.1.all (edgeInRange i.1 i.2.1) &&
  decide (0 < i.2.2.2) &&
  c.1.all (fun a => c.2.1.all fun b =>
    i.2.2.1.any fun e => decide (a = e.1) && decide (b = e.2)) &&
  pairNodup c.2.2 &&
  c.2.2.all (fun s =>
    c.1.any (fun a => decide (a = s.1)) && c.2.1.any (fun b => decide (b = s.2))) &&
  decide (i.2.2.2 < c.2.2.length + 1)

/-- **Soundness.** A passing certificate witnesses well-formedness and feasibility. -/
private theorem check_sound {i : MaximumEdgeBicliqueInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MaximumEdgeBicliqueFeasible i := by
  classical
  obtain ⟨p, q, E, K⟩ := i
  obtain ⟨A, B, S⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    pairNodup_eq_true_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hEnd, hErange⟩, hKpos⟩, hAB⟩, hSnd⟩, hSin⟩, hKS⟩ := h
  have hErange' : ∀ e ∈ E, e.1 < p ∧ e.2 < q := by
    intro e he
    simpa [edgeInRange, Bool.and_eq_true, decide_eq_true_eq] using hErange e he
  refine ⟨⟨hEnd, hErange', hKpos⟩, ?_⟩
  let As : Finset (Fin p) := Finset.univ.filter fun a => (a : ℕ) ∈ A
  let Bs : Finset (Fin q) := Finset.univ.filter fun b => (b : ℕ) ∈ B
  refine ⟨As, Bs, ?_, ?_⟩
  · intro a ha b hb
    have haA : (a : ℕ) ∈ A := (Finset.mem_filter.mp ha).2
    have hbB : (b : ℕ) ∈ B := (Finset.mem_filter.mp hb).2
    obtain ⟨e, he, h1, h2⟩ := hAB (a : ℕ) haA (b : ℕ) hbB
    rcases e with ⟨u, v⟩
    simp only at h1 h2
    subst h1 h2
    exact he
  · have hsub : S.toFinset ⊆ (As ×ˢ Bs).image fun ab => ((ab.1 : ℕ), (ab.2 : ℕ)) := by
      intro s hs
      have hsS : s ∈ S := List.mem_toFinset.mp hs
      obtain ⟨⟨a, haA, ha1⟩, ⟨b, hbB, hb2⟩⟩ := hSin s hsS
      obtain ⟨e, heE, he1, he2⟩ := hAB a haA b hbB
      have hsr : s.1 < p ∧ s.2 < q := by
        have := hErange' e heE
        omega
      refine Finset.mem_image.mpr ⟨(⟨s.1, hsr.1⟩, ⟨s.2, hsr.2⟩), ?_, by rcases s with ⟨u, v⟩; rfl⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · simpa [ha1] using haA
      · simpa [hb2] using hbB
    have hcard : S.length ≤ As.card * Bs.card := by
      calc S.length = S.toFinset.card := (List.toFinset_card_of_nodup hSnd).symm
        _ ≤ ((As ×ˢ Bs).image fun ab => ((ab.1 : ℕ), (ab.2 : ℕ))).card := Finset.card_le_card hsub
        _ ≤ (As ×ˢ Bs).card := Finset.card_image_le
        _ = As.card * Bs.card := Finset.card_product As Bs
    dsimp only
    omega

/-- The certificate constructed from a witnessing biclique `(A, B)`. -/
private noncomputable def certificateOf (i : MaximumEdgeBicliqueInstance) (A : Finset (Fin i.1))
    (B : Finset (Fin i.2.1)) : Certificate :=
  let As := A.toList.map Fin.val
  let Bs := B.toList.map Fin.val
  (As, Bs, i.2.2.1.filter fun e => decide (e.1 ∈ As) && decide (e.2 ∈ Bs))

/-- **Completeness.** A well-formed feasible instance passes the certificate of its biclique. -/
private theorem check_complete {i : MaximumEdgeBicliqueInstance} (hw : WellFormed i)
    {A : Finset (Fin i.1)} {B : Finset (Fin i.2.1)}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, ((a : ℕ), (b : ℕ)) ∈ i.2.2.1) (hK : i.2.2.2 ≤ A.card * B.card) :
    check i (certificateOf i A B) = true := by
  classical
  obtain ⟨p, q, E, K⟩ := i
  obtain ⟨hEnd, hErange, hKpos⟩ := hw
  dsimp only at A B hAB hK hEnd hErange hKpos ⊢
  let As := A.toList.map Fin.val
  let Bs := B.toList.map Fin.val
  let S := E.filter fun e => decide (e.1 ∈ As) && decide (e.2 ∈ Bs)
  have hSsub : (A ×ˢ B).image (fun ab => ((ab.1 : ℕ), (ab.2 : ℕ))) ⊆ S.toFinset := by
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have hmemE : ((a : ℕ), (b : ℕ)) ∈ E := hAB a ha b hb
    have haAs : (a : ℕ) ∈ As := List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
    have hbBs : (b : ℕ) ∈ Bs := List.mem_map.mpr ⟨b, Finset.mem_toList.mpr hb, rfl⟩
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmemE, by simp [haAs, hbBs]⟩)
  have hinj : Function.Injective (fun ab : Fin p × Fin q => ((ab.1 : ℕ), (ab.2 : ℕ))) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.mk.injEq, Fin.val_inj] at h
    exact Prod.ext h.1 h.2
  have hKS : K ≤ S.length := by
    calc K ≤ A.card * B.card := hK
      _ = (A ×ˢ B).card := (Finset.card_product A B).symm
      _ = ((A ×ˢ B).image fun ab => ((ab.1 : ℕ), (ab.2 : ℕ))).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S.toFinset.card := Finset.card_le_card hSsub
      _ ≤ S.length := List.toFinset_card_le S
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, pairNodup_eq_true_iff]
  refine ⟨⟨⟨⟨⟨⟨hEnd, fun e he => ?_⟩, hKpos⟩, fun a ha b hb => ?_⟩, hEnd.filter _⟩, fun s hs => ?_⟩,
    decide_eq_true (Nat.lt_succ_of_le hKS)⟩
  · simp [edgeInRange, hErange e he]
  · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
    exact ⟨((a' : ℕ), (b' : ℕ)), hAB a' (Finset.mem_toList.mp ha') b' (Finset.mem_toList.mp hb'),
      rfl, rfl⟩
  · obtain ⟨-, hfilt⟩ := List.mem_filter.mp hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfilt
    exact ⟨⟨s.1, hfilt.1, rfl⟩, ⟨s.2, hfilt.2, rfl⟩⟩

/-! ### The check on raw bit strings -/

/-- A raw edge `e` lies within `(p, q)` read from `delimit P ++ Q`. -/
private def edgeInRangeRaw (pq e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame pq)) &&
    decide (decodeNat (afterFrame e) < decodeNat (afterFrame pq))

/-- Two raw `ℕ × ℕ` payloads decode as equal pairs. -/
private def pairEqRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame k) = decodeNat (firstFrame p)) &&
    decide (decodeNat (afterFrame k) = decodeNat (afterFrame p))

/-- Two raw `ℕ` payloads decode as equal natural numbers. -/
private def natEqRaw (k a : List Bool) : Bool :=
  decide (decodeNat a = decodeNat k)

/-- No two payloads in a list of raw `ℕ × ℕ` payloads decode as equal pairs. -/
private def nodupPairBlocks : List (List Bool) → Bool
  | [] => true
  | b :: bs => !bs.any (pairEqRaw b) && nodupPairBlocks bs

/-- Pairwise distinctness of a raw framed list of `ℕ × ℕ` payloads. -/
private def nodupPairRaw (xs : List Bool) : Bool :=
  match undelimitBlocks xs with
  | some bs => nodupPairBlocks bs
  | none => false

/-- State `delimit [v] ++ xs` of the bounded-iteration pass for `nodupPairRaw`. -/
private def stN (v : Bool) (xs : List Bool) : List Bool :=
  delimit [v] ++ xs

/-- One step of the distinctness loop: check that the first frame does not recur in the tail. -/
private def stepN (s : List Bool) : List Bool :=
  let v := (firstFrame s).headD false
  let xs := afterFrame s
  stN (v && (xs.isEmpty || ((undelimit xs).isSome &&
    !anyF pairEqRaw (firstFrame xs) (afterFrame xs)))) (afterFrame xs)

private theorem stepN_iterate : ∀ (k : ℕ) (bs : List (List Bool)) (v : Bool),
    bs.length ≤ k →
      stepN^[k] (stN v (bs.map delimit).flatten) = stN (v && nodupPairBlocks bs) [] := by
  intro k
  induction k with
  | zero =>
    intro bs v h
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    simp [nodupPairBlocks]
  | succ k ih =>
    intro bs v h
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil =>
      have hfix : stepN (stN v []) = stN v [] := by
        simp only [stepN, stN, firstFrame_delimit, afterFrame_delimit, List.headD_cons,
          List.isEmpty_nil, Bool.true_or, Bool.and_true, afterFrame_nil]
      simpa [nodupPairBlocks, hfix] using ih [] v (by simp)
    | cons b bs =>
      have hne : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      have hs : stepN (stN v ((b :: bs).map delimit).flatten) =
          stN (v && !bs.any (pairEqRaw b)) (bs.map delimit).flatten := by
        simp only [List.map_cons, List.flatten_cons, stepN, stN, firstFrame_delimit,
          afterFrame_delimit, List.headD_cons, hne, Bool.false_or, undelimit_delimit,
          Option.isSome_some, Bool.true_and, anyF, undelimitBlocks_flatten_delimit]
      rw [hs, ih bs (v && !bs.any (pairEqRaw b)) (by simp at h; omega)]
      simp only [nodupPairBlocks, Bool.and_assoc]

private theorem length_stepN (s : List Bool) : (stepN s).length ≤ s.length + 3 := by
  have h₁ := length_afterFrame_le s
  have h₂ := length_afterFrame_le (afterFrame s)
  simp only [stepN, stN, List.length_append, length_delimit, List.length_cons, List.length_nil]
  omega

private theorem polyPairEqRaw : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
  combine Bool.and (polyNatEq (polyFirstFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyStepN : IsPolyTime stepN := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hv : IsPolyTime fun s => (firstFrame s).headD false := polyHead hF
  have hcur : IsPolyTime fun s => firstFrame (afterFrame s) := hA.comp hF
  have hrest : IsPolyTime fun s => afterFrame (afterFrame s) := hA.comp hA
  have hok := combine Bool.and hv (combine Bool.or (hA.comp polyIsEmpty)
    (combine Bool.and (hA.comp polyUndelimitIsSome)
      (polyNotB (polyAnyF polyPairEqRaw hcur hrest))))
  exact polyPack (hok.comp isPolyTime_singleton) hrest

private theorem polyNodupPairRaw : IsPolyTime nodupPairRaw := by
  let init (xs : List Bool) : List Bool := stN true xs
  have hid : IsPolyTime (fun xs : List Bool => xs) := by
    have h := polyScan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) ()
    have he : scan (fun (_ : Unit) (b : Bool) => ((), [b])) (fun _ => []) () = id := by
      funext xs
      induction xs with
      | nil => rfl
      | cons b xs ih => simpa [scan] using ih
    rwa [he] at h
  have hinit : IsPolyTime init := polyPack (polyConst [true]) hid
  have hiter := IsPolyTime.iterate polyStepN 9 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepN t
    omega
  have hloop := (hinit.comp hiter).comp (polyHead polyFirstFrame)
  have hres := combine Bool.and polyUndelimitBlocksIsSome hloop
  convert hres using 2 with xs
  simp only [Function.comp_apply]
  cases hx : undelimitBlocks xs with
  | none => simp [nodupPairRaw, hx]
  | some bs =>
    have ex := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hx
    have hlen : bs.length ≤ (bitEncode (init xs)).length + 1 := by
      have hb := Cslib.Complexity.PolynomialEncoding.blocks_length_le hx
      rw [length_bitEncode_bits]
      simp only [init, stN, List.length_append, length_delimit, List.length_cons, List.length_nil]
      omega
    have hi : init xs = stN true (bs.map delimit).flatten := by simp only [init]; rw [← ex]
    simp only [nodupPairRaw, hx, Option.isSome_some, Bool.true_and]
    rw [hi, stepN_iterate _ bs true (by rw [← hi]; exact hlen)]
    simp only [stN, firstFrame_delimit, List.headD_cons, Bool.true_and]

/-- Given `c = delimit a ++ E` and `b`, tests whether `(a, b)` occurs in `E`. -/
private def pairInEdgesRaw (c b : List Bool) : Bool :=
  anyF pairEqRaw (delimit (firstFrame c) ++ b) (afterFrame c)

/-- Given `c = delimit B ++ E` and `a`, tests whether `(a, b) ∈ E` for every `b ∈ B`. -/
private def allBInEdgesRaw (c a : List Bool) : Bool :=
  allF pairInEdgesRaw (delimit a ++ afterFrame c) (firstFrame c)

/-- Given `ab = delimit A ++ B` and `s`, tests whether `s.1 ∈ A` and `s.2 ∈ B`. -/
private def edgeInABRaw (ab s : List Bool) : Bool :=
  anyF natEqRaw (firstFrame s) (firstFrame ab) && anyF natEqRaw (afterFrame s) (afterFrame ab)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  let P := firstFrame x
  let x₁ := afterFrame x
  let Q := firstFrame x₁
  let x₂ := afterFrame x₁
  let E := firstFrame x₂
  let K := afterFrame x₂
  let A := firstFrame w
  let w₁ := afterFrame w
  let B := firstFrame w₁
  let S := afterFrame w₁
  nodupPairRaw E &&
  allF edgeInRangeRaw (delimit P ++ Q) E &&
  !K.isEmpty &&
  allF allBInEdgesRaw (delimit B ++ E) A &&
  nodupPairRaw S &&
  allF edgeInABRaw (delimit A ++ B) S &&
  frameLt K (delimit [] ++ S)

/-- **The verifier.** The instance and the certificate decode, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaximumEdgeBicliqueInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check agrees with `check` on decoded inputs -/

private theorem pairEqRaw_eq {k p : List Bool} {e e' : ℕ × ℕ}
    (hk : bitDecode k = some e) (hp : bitDecode p = some e') :
    pairEqRaw k p = (decide (e.1 = e'.1) && decide (e.2 = e'.2)) := by
  obtain ⟨hk₁, hk₂⟩ := decode_pair_fields hk
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  simp only [pairEqRaw, Option.some.inj hk₁, Option.some.inj hk₂,
    Option.some.inj hp₁, Option.some.inj hp₂]

private theorem nodupPairRaw_decode {x : List Bool} {es : List (ℕ × ℕ)}
    (h : bitDecode (α := List (ℕ × ℕ)) x = some es) :
    nodupPairRaw x = pairNodup es := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some es at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  simp only [nodupPairRaw, hb]
  clear h hb hm
  induction hf with
  | nil => rfl
  | @cons b e bs es hbe htl ih =>
    simp only [nodupPairBlocks, pairNodup, ih]
    congr 2
    clear ih
    induction htl with
    | nil => rfl
    | @cons b' e' bs' es' hbe' _ ih' =>
      simp only [List.any_cons, ih', pairEqRaw_eq hbe hbe']

private theorem frameLt_cons_nil_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) (k : List Bool) :
    frameLt k (delimit [] ++ x) = decide (decodeNat k < as.length + 1) := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hl := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some bitDecode hm
  simp [frameLt, Cslib.Complexity.PolynomialEncoding.blocks_delimit, hb, hl]

private theorem checkRaw_eq {x w : List Bool} {i : MaximumEdgeBicliqueInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨p, q, E, K⟩ := i
  obtain ⟨A, B, S⟩ := c
  obtain ⟨hP, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hQ, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hA, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hB, hS⟩ := decode_pair_fields hw₁
  have ep : decodeNat (firstFrame x) = p := Option.some.inj hP
  have eq' : decodeNat (firstFrame (afterFrame x)) = q := Option.some.inj hQ
  have ek : decodeNat (afterFrame (afterFrame (afterFrame x))) = K := Option.some.inj hK
  have hKpos : (!(afterFrame (afterFrame (afterFrame x))).isEmpty) = decide (0 < K) := by
    rw [← ek]
    cases h : afterFrame (afterFrame (afterFrame x)) with
    | nil => rfl
    | cons b bs =>
      have hne : decodeNat (b :: bs) ≠ 0 := by
        rw [ne_eq, decodeNat_eq_zero_iff]
        exact List.cons_ne_nil b bs
      have hpos : 0 < decodeNat (b :: bs) := Nat.pos_of_ne_zero hne
      simp [hpos]
  have hEr : allF edgeInRangeRaw (delimit (firstFrame x) ++ firstFrame (afterFrame x))
      (firstFrame (afterFrame (afterFrame x))) = E.all (edgeInRange p q) := by
    refine allF_decode hE fun e ev he => ?_
    obtain ⟨he₁, he₂⟩ := decode_pair_fields he
    simp only [edgeInRangeRaw, firstFrame_delimit, afterFrame_delimit, edgeInRange,
      Option.some.inj he₁, Option.some.inj he₂, ep, eq']
  have hAB : allF allBInEdgesRaw
      (delimit (firstFrame (afterFrame w)) ++ firstFrame (afterFrame (afterFrame x)))
      (firstFrame w) =
      A.all (fun a => B.all fun b => E.any fun e => decide (a = e.1) && decide (b = e.2)) := by
    refine allF_decode hA fun a av ha => ?_
    simp only [allBInEdgesRaw, firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hB fun b bv hb => ?_
    simp only [pairInEdgesRaw, firstFrame_delimit, afterFrame_delimit]
    refine anyF_decode hE fun e ev he => ?_
    obtain ⟨he₁, he₂⟩ := decode_pair_fields he
    simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj ha,
      Option.some.inj hb, Option.some.inj he₁, Option.some.inj he₂]
  have hSin : allF edgeInABRaw (delimit (firstFrame w) ++ firstFrame (afterFrame w))
      (afterFrame (afterFrame w)) =
      S.all (fun s => A.any (fun a => decide (a = s.1)) && B.any (fun b => decide (b = s.2))) := by
    refine allF_decode hS fun s sv hs => ?_
    obtain ⟨hs₁, hs₂⟩ := decode_pair_fields hs
    simp only [edgeInABRaw, firstFrame_delimit, afterFrame_delimit]
    exact congrArg₂ (· && ·)
      (anyF_decode hA fun a av ha => by
        simp only [natEqRaw, Option.some.inj ha, Option.some.inj hs₁])
      (anyF_decode hB fun b bv hb => by
        simp only [natEqRaw, Option.some.inj hb, Option.some.inj hs₂])
  simp only [checkRaw, check, nodupPairRaw_decode hE, hEr, hKpos, hAB, nodupPairRaw_decode hS,
    hSin, frameLt_cons_nil_decode hS, ek]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEdgeInRange : IsPolyTime fun s => edgeInRangeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (polyNatLt (hA.comp hF) (hF.comp hF))
      (polyNatLt (hA.comp hA) (hF.comp hA))
  have hNatEq : IsPolyTime fun s => natEqRaw (firstFrame s) (afterFrame s) :=
    polyNatEq hA hF
  have hPairInEdges : IsPolyTime fun s => pairInEdgesRaw (firstFrame s) (afterFrame s) :=
    polyAnyF polyPairEqRaw (polyPack (hF.comp hF) hA) (hF.comp hA)
  have hAllB : IsPolyTime fun s => allBInEdgesRaw (firstFrame s) (afterFrame s) :=
    polyAllF hPairInEdges (polyPack hA (hF.comp hA)) (hF.comp hF)
  have hEdgeInAB : IsPolyTime fun s => edgeInABRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (polyAnyF hNatEq (hA.comp hF) (hF.comp hF))
      (polyAnyF hNatEq (hA.comp hA) (hF.comp hA))
  have hP := hX.comp hF
  have hX₁ := hX.comp hA
  have hQ := hX₁.comp hF
  have hX₂ := hX₁.comp hA
  have hE := hX₂.comp hF
  have hK := hX₂.comp hA
  have hAw := hW.comp hF
  have hW₁ := hW.comp hA
  have hBw := hW₁.comp hF
  have hSw := hW₁.comp hA
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and
        (combine Bool.and
          (combine Bool.and
            (combine Bool.and (hE.comp polyNodupPairRaw)
              (polyAllF hEdgeInRange (polyPack hP hQ) hE))
            (polyNotB (hK.comp polyIsEmpty)))
          (polyAllF hAllB (polyPack hBw hE) hAw))
        (hSw.comp polyNodupPairRaw))
      (polyAllF hEdgeInAB (polyPack hAw hBw) hSw))
    (polyFrameLt hK (polyPack (polyConst []) hSw))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MaximumEdgeBicliqueInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          polyDecodable_nat)) polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

private theorem length_encode_pairs_le (S : List (ℕ × ℕ)) (m : ℕ)
    (h : ∀ s ∈ S, s.1.size ≤ m ∧ s.2.size ≤ m) :
    (bitEncode S).length ≤ S.length * (6 * m + 3) := by
  induction S with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons s S ih =>
    have hs := h s (by simp)
    have hS := ih fun t ht => h t (by simp [ht])
    change (delimit (bitEncode s) ++ bitEncode S).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

/-- **The certificate is short.** On an encoding `x` of a well-formed feasible instance, the
certificate of a witnessing biclique has at most `21 * (|x| + 1)²` bits. -/
private theorem length_certificateOf_le_of_decode {x : List Bool}
    {i : MaximumEdgeBicliqueInstance} (hx : bitDecode x = some i) (hw : WellFormed i)
    {A : Finset (Fin i.1)} {B : Finset (Fin i.2.1)}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, ((a : ℕ), (b : ℕ)) ∈ i.2.2.1) (hK : i.2.2.2 ≤ A.card * B.card) :
    (bitEncode (certificateOf i A B)).length ≤ 21 * (x.length + 1) ^ 2 := by
  classical
  obtain ⟨p, q, E, K⟩ := i
  obtain ⟨Pp, r₁, rfl, hPp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Qp, r₂, rfl, hQp, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Ep, Kp, rfl, hEp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  obtain ⟨-, hErange, hKpos⟩ := hw
  dsimp only at A B hAB hK hErange hKpos ⊢
  have hp_size : p.size ≤ Pp.length + 1 := by
    rw [← Option.some.inj hPp, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Pp
  have hq_size : q.size ≤ Qp.length + 1 := by
    rw [← Option.some.inj hQp, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Qp
  have hElen : E.length ≤ Ep.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hEp
  set N := (delimit Pp ++ (delimit Qp ++ (delimit Ep ++ Kp))).length
  have hPpN : Pp.length ≤ N := by
    simp only [N, List.length_append, length_delimit]; omega
  have hQpN : Qp.length ≤ N := by
    simp only [N, List.length_append, length_delimit]; omega
  have hEpN : Ep.length ≤ N := by
    simp only [N, List.length_append, length_delimit]; omega
  have hApos : 0 < A.card := by
    by_contra h
    have h0 : A.card = 0 := by omega
    rw [h0, zero_mul] at hK
    omega
  have hBpos : 0 < B.card := by
    by_contra h
    have h0 : B.card = 0 := by omega
    rw [h0, mul_zero] at hK
    omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp hApos
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp hBpos
  have hAcard : A.card ≤ E.length := by
    have hinj : Function.Injective (fun a : Fin p => ((a : ℕ), (b₀ : ℕ))) := fun u v h =>
      Fin.val_inj.mp (congrArg Prod.fst h)
    calc A.card = (A.image fun a : Fin p => ((a : ℕ), (b₀ : ℕ))).card :=
          (Finset.card_image_of_injective A hinj).symm
      _ ≤ E.toFinset.card := Finset.card_le_card fun e he => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
          exact List.mem_toFinset.mpr (hAB a ha b₀ hb₀)
      _ ≤ E.length := List.toFinset_card_le E
  have hBcard : B.card ≤ E.length := by
    have hinj : Function.Injective (fun b : Fin q => ((a₀ : ℕ), (b : ℕ))) := fun u v h =>
      Fin.val_inj.mp (congrArg Prod.snd h)
    calc B.card = (B.image fun b : Fin q => ((a₀ : ℕ), (b : ℕ))).card :=
          (Finset.card_image_of_injective B hinj).symm
      _ ≤ E.toFinset.card := Finset.card_le_card fun e he => by
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
          exact List.mem_toFinset.mpr (hAB a₀ ha₀ b hb)
      _ ≤ E.length := List.toFinset_card_le E
  let As := A.toList.map Fin.val
  let Bs := B.toList.map Fin.val
  let S := E.filter fun e => decide (e.1 ∈ As) && decide (e.2 ∈ Bs)
  have hAs_enc : (bitEncode As).length ≤ N * (2 * (N + 1) + 1) := by
    have h1 := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le As (N + 1)
      fun a ha => by
        obtain ⟨a', -, rfl⟩ := List.mem_map.mp ha
        exact (Nat.size_le_size a'.isLt.le).trans (by omega)
    have hlen : As.length ≤ N := by simp only [As, List.length_map, Finset.length_toList]; omega
    exact h1.trans (Nat.mul_le_mul_right _ hlen)
  have hBs_enc : (bitEncode Bs).length ≤ N * (2 * (N + 1) + 1) := by
    have h1 := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le Bs (N + 1)
      fun b hb => by
        obtain ⟨b', -, rfl⟩ := List.mem_map.mp hb
        exact (Nat.size_le_size b'.isLt.le).trans (by omega)
    have hlen : Bs.length ≤ N := by simp only [Bs, List.length_map, Finset.length_toList]; omega
    exact h1.trans (Nat.mul_le_mul_right _ hlen)
  have hS_enc : (bitEncode S).length ≤ N * (6 * (N + 1) + 3) := by
    have h1 := length_encode_pairs_le S (N + 1) fun s hs => by
      have hsE : s ∈ E := (List.mem_filter.mp hs).1
      have hsr := hErange s hsE
      exact ⟨(Nat.size_le_size hsr.1.le).trans (by omega),
        (Nat.size_le_size hsr.2.le).trans (by omega)⟩
    have hlen : S.length ≤ N := (List.length_filter_le _ E).trans (by omega)
    exact h1.trans (Nat.mul_le_mul_right _ hlen)
  change (delimit (bitEncode As) ++ (delimit (bitEncode Bs) ++ bitEncode S)).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-- **MAXIMUM EDGE BICLIQUE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem maximumEdgeBiclique_mem_NP :
    maximumEdgeBicliqueDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 21 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaximumEdgeBicliqueInstance) x with
  | none =>
    simp [maximumEdgeBicliqueDec, verify, hx]
  | some i =>
    simp only [maximumEdgeBicliqueDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, A, B, hAB, hK⟩
      refine ⟨bitEncode (certificateOf i A B), ?_, ?_⟩
      · simpa using length_certificateOf_le_of_decode hx hw hAB hK
      · simp [verify, hx, bitDecode_bitEncode, checkRaw_eq hx (bitDecode_bitEncode _),
          check_complete hw hAB hK]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MaximumEdgeBiclique
