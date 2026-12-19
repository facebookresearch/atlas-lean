/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.EquivalenceDeletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# EQUIVALENCE DELETION belongs to NP

A certificate for an instance `(n, C, K)` is a pair `(T, M)` consisting of a list `T` of variables
set to true and a list `M` of Booleans, one per equivalence in `C`, marking the equivalences to
delete. Every variable not listed in `T` is set to false, so `T` only needs the true variables that
actually occur in `C` and stays short even when `n` is large. The check `check (n, C, K) (T, M)`
tests that `0 < K`, that every literal in `C` has variable below `n`, that `M` has the same length
as `C`, that every equivalence whose mark in `M` is `false` is satisfied by the assignment of `T`,
and that at most `K` entries of `M` are `true`.

* `check_sound`, `check_complete`: a passing certificate yields a well-formed instance with an
  assignment of `0, …, n - 1` and a kept sublist of `C` of satisfied equivalences omitting at most
  `K` entries; conversely, every well-formed feasible instance admits a passing certificate whose
  canonical bitstring encoding has length at most `3 (|x| + 1)²` on any encoding `x` of the
  instance (`length_certificate_le`).
* `checkRaw`, `checkRaw_eq`, `polyCheckRaw`: the check on raw bit strings, built from the
  polynomial-time loops over frames in `Cslib.Complexity.PolynomialEncoding.FrameLoop` and a
  finite-state scan (`Cslib.Complexity.PolynomialEncoding.StreamScan.blocks`) that emits one empty
  frame per `true` entry of `M` for comparison against `K` via `frameLt`.
* `equivalenceDeletion_mem_NP`: EQUIVALENCE DELETION belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EquivalenceDeletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: the variables set to true, and one deletion mark per equivalence. -/
private abbrev Certificate := List ℕ × List Bool

/-- Whether an equivalence `(l₁, l₂)` holds under the assignment setting variables in `T` to true
and all other variables to false. -/
private def equivSatB (T : List ℕ) (e : (ℕ × Bool) × (ℕ × Bool)) : Bool :=
  (T.any (fun t => decide (t = e.1.1)) == e.1.2) ==
    (T.any (fun t => decide (t = e.2.1)) == e.2.2)

/-- The check of a certificate `(T, M)` against a decoded instance `(n, C, K)`: `0 < K`, every
variable in `C` is below `n`, `M` has one mark per equivalence in `C`, every unmarked equivalence is
satisfied under `T`, and at most `K` equivalences are marked deleted. -/
private def check (i : EquivalenceDeletionInstance) (c : Certificate) : Bool :=
  decide (0 < i.2.2) &&
    i.2.1.all (fun e => decide (e.1.1 < i.1) && decide (e.2.1 < i.1)) &&
    (decide (i.2.1.length = c.2.length) &&
      (i.2.1.zip c.2).all fun p => p.2 || equivSatB c.1 p.1) &&
    decide (c.2.count true ≤ i.2.2)

/-- **Soundness.** A passing certificate yields a well-formed feasible instance. -/
private theorem check_sound {i : EquivalenceDeletionInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ EquivalenceDeletionFeasible i := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨T, M⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hKpos, hvars⟩, hlen, hmarks⟩, hcnt⟩ := h
  have hwf : WellFormed (n, C, K) := ⟨hvars, hKpos⟩
  have hsub : ∀ (es : List ((ℕ × Bool) × (ℕ × Bool))) (ms : List Bool),
      es.length = ms.length →
      (∀ p ∈ es.zip ms, p.2 = true ∨ equivSatB T p.1 = true) →
      ∃ kept : List ((ℕ × Bool) × (ℕ × Bool)),
        kept.Sublist es ∧ kept.length + ms.count true = es.length ∧
          ∀ e ∈ kept, equivSatB T e = true := by
    intro es
    induction es with
    | nil =>
      intro ms hm _
      cases ms with
      | nil => exact ⟨[], List.Sublist.slnil, rfl, by simp⟩
      | cons _ _ => simp at hm
    | cons e es ih =>
      intro ms hm hall
      cases ms with
      | nil => simp at hm
      | cons m ms =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hm
        simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hall
        obtain ⟨kept, hks, hkl, hke⟩ := ih ms hm hall.2
        cases m with
        | true =>
          refine ⟨kept, List.Sublist.cons e hks, ?_, hke⟩
          simp only [List.count_cons_self, List.length_cons]
          omega
        | false =>
          refine ⟨e :: kept, List.Sublist.cons_cons e hks, ?_, ?_⟩
          · simp only [List.count_cons_of_ne (by decide : false ≠ true), List.length_cons]
            omega
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hall.1.resolve_left (by decide)
            · exact hke x hx
  obtain ⟨kept, hks, hkl, hke⟩ := hsub C M hlen hmarks
  let assign : List Bool := (List.range n).map fun x => T.any fun t => decide (t = x)
  refine ⟨hwf, assign, by simp [assign], kept, hks, by dsimp only; omega, fun e he => ?_⟩
  have heC : e ∈ C := hks.subset he
  have hlt := hvars e heC
  have hag₁ : assign.getD e.1.1 false = T.any fun t => decide (t = e.1.1) := by
    simp [assign, List.getD_eq_getElem?_getD, hlt.1]
  have hag₂ : assign.getD e.2.1 false = T.any fun t => decide (t = e.2.1) := by
    simp [assign, List.getD_eq_getElem?_getD, hlt.2]
  have hsat := hke e he
  unfold equivSatB at hsat
  rw [← hag₁, ← hag₂] at hsat
  unfold EquivSatisfied CNFLiteral.Satisfies
  simpa [beq_iff_eq] using hsat

/-- **Completeness.** Every well-formed feasible instance admits a passing certificate whose true
variable list has length at most `2 |C|`, contains only variables below `n`, and whose deletion mask
has length `|C|`. -/
private theorem check_complete {i : EquivalenceDeletionInstance} (hw : WellFormed i)
    (hf : EquivalenceDeletionFeasible i) :
    ∃ c : Certificate, check i c = true ∧ c.1.length ≤ 2 * i.2.1.length ∧
      (∀ t ∈ c.1, t < i.1) ∧ c.2.length = i.2.1.length := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨hvars, hKpos⟩ := hw
  obtain ⟨assign, -, kept, hsub, hK, hsat⟩ := hf
  dsimp only at hvars hKpos hsub hK hsat ⊢
  let v : ℕ → Bool := fun x => assign.getD x false
  let T : List ℕ := (C.flatMap fun e => [e.1.1, e.2.1]).filter v
  have hTlen : T.length ≤ 2 * C.length := by
    refine (List.length_filter_le _ _).trans ?_
    simp [List.length_flatMap, Nat.mul_comm]
  have hTlt : ∀ t ∈ T, t < n := by
    intro t ht
    simp only [T, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      at ht
    obtain ⟨⟨e, he, rfl | rfl⟩, -⟩ := ht
    · exact (hvars e he).1
    · exact (hvars e he).2
  have hagree : ∀ e ∈ C,
      (T.any fun t => decide (t = e.1.1)) = v e.1.1 ∧
      (T.any fun t => decide (t = e.2.1)) = v e.2.1 := by
    intro e he
    have hmem : ∀ x, (x = e.1.1 ∨ x = e.2.1) →
        (T.any fun t => decide (t = x)) = v x := by
      intro x hx
      rw [Bool.eq_iff_iff, List.any_eq_true]
      simp only [T, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq]
      exact ⟨fun ⟨t, ⟨_, ht⟩, htx⟩ => htx ▸ ht, fun hv => ⟨x, ⟨⟨e, he, hx⟩, hv⟩, rfl⟩⟩
    exact ⟨hmem e.1.1 (Or.inl rfl), hmem e.2.1 (Or.inr rfl)⟩
  have hmask : ∀ {l₁ l₂ : List ((ℕ × Bool) × (ℕ × Bool))}, l₁.Sublist l₂ →
      ∃ M : List Bool, M.length = l₂.length ∧ M.count true + l₁.length = l₂.length ∧
        ∀ p ∈ l₂.zip M, p.2 = false → p.1 ∈ l₁ := by
    intro l₁ l₂ hs
    induction hs with
    | slnil => exact ⟨[], rfl, rfl, by simp⟩
    | @cons l₁ l₂ e _ ih =>
      obtain ⟨M, hl, hc, hm⟩ := ih
      refine ⟨true :: M, by simp [hl], ?_, ?_⟩
      · simp only [List.count_cons_self, List.length_cons]
        omega
      · intro p hp hpf
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Bool.noConfusion hpf
        · exact hm p hp hpf
    | @cons_cons l₁ l₂ e _ ih =>
      obtain ⟨M, hl, hc, hm⟩ := ih
      refine ⟨false :: M, by simp [hl], ?_, ?_⟩
      · simp only [List.count_cons_of_ne (by decide : false ≠ true), List.length_cons]
        omega
      · intro p hp hpf
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hm p hp hpf)
  obtain ⟨M, hMlen, hMcnt, hMmem⟩ := hmask hsub
  refine ⟨(T, M), ?_, hTlen, hTlt, hMlen⟩
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hKpos, hvars⟩, hMlen.symm, fun p hp => ?_⟩, by omega⟩
  cases hpm : p.2 with
  | true => exact Or.inl rfl
  | false =>
    right
    have hpC : p.1 ∈ C := (List.of_mem_zip hp).1
    have hpk : p.1 ∈ kept := hMmem p hp hpm
    have hps := hsat p.1 hpk
    obtain ⟨ha₁, ha₂⟩ := hagree p.1 hpC
    unfold equivSatB
    rw [ha₁, ha₂]
    unfold EquivSatisfied CNFLiteral.Satisfies at hps
    simpa [v, beq_iff_eq] using hps

/-! ### The check on raw bit strings -/

/-- Both literals of a raw equivalence `e` have variables below `N`, read on `delimit N ++ e`. -/
private def equivBoundsRaw (N e : List Bool) : Bool :=
  decide (decodeNat (firstFrame (firstFrame e)) < decodeNat N) &&
    decide (decodeNat (firstFrame (afterFrame e)) < decodeNat N)

/-- Either the deletion mark `m` is `true` or the raw equivalence `e` is satisfied under the raw
true-variable list `T`, read on `delimit T ++ delimit e ++ m`. -/
private def equivMarkRaw (T e m : List Bool) : Bool :=
  m.headD false ||
    ((anyF (fun x t => decide (decodeNat t = decodeNat x)) (firstFrame (firstFrame e)) T ==
        (afterFrame (firstFrame e)).headD false) ==
      (anyF (fun x t => decide (decodeNat t = decodeNat x)) (firstFrame (afterFrame e)) T ==
        (afterFrame (afterFrame e)).headD false))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  !(afterFrame (afterFrame x)).isEmpty &&
    allF equivBoundsRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    all2 equivMarkRaw (firstFrame w) (firstFrame (afterFrame x)) (afterFrame w) &&
    !frameLt (afterFrame (afterFrame x))
      (Cslib.Complexity.PolynomialEncoding.StreamScan.blocks []
        (fun b => if b then [false] else []) (fun _ => []) (afterFrame w))

/-! ### The raw check reads the decoded instance -/

/-- On a decoded instance and certificate, the raw check agrees with `check`. -/
private theorem checkRaw_eq {x w : List Bool} {i : EquivalenceDeletionInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨T, M⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hT, hM⟩ := decode_pair_fields hw
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hpos : (!(afterFrame (afterFrame x)).isEmpty) = decide (0 < K) := by
    rw [← eK, Bool.eq_iff_iff]
    simp [Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
  have hbounds : allF equivBoundsRaw (firstFrame x) (firstFrame (afterFrame x)) =
      C.all (fun e => decide (e.1.1 < n) && decide (e.2.1 < n)) := by
    rw [allF_decode hC]
    intro eb e he
    obtain ⟨⟨x₁, b₁⟩, ⟨x₂, b₂⟩⟩ := e
    obtain ⟨hl₁, hl₂⟩ := decode_pair_fields he
    obtain ⟨hx₁', -⟩ := decode_pair_fields hl₁
    obtain ⟨hx₂', -⟩ := decode_pair_fields hl₂
    simp only [equivBoundsRaw, Option.some.inj hx₁', Option.some.inj hx₂', en]
  have hmarks : all2 equivMarkRaw (firstFrame w) (firstFrame (afterFrame x)) (afterFrame w) =
      (decide (C.length = M.length) &&
        (C.zip M).all fun p => p.2 || equivSatB T p.1) := by
    refine all2_decode hC hM (Q := fun e m => m || equivSatB T e) fun eb mb e m he hm => ?_
    obtain ⟨⟨x₁, b₁⟩, ⟨x₂, b₂⟩⟩ := e
    obtain ⟨hl₁, hl₂⟩ := decode_pair_fields he
    obtain ⟨hx₁', hb₁⟩ := decode_pair_fields hl₁
    obtain ⟨hx₂', hb₂⟩ := decode_pair_fields hl₂
    simp only [equivMarkRaw, equivSatB, bool_eq_of_decode hm, bool_eq_of_decode hb₁,
      bool_eq_of_decode hb₂, List.headD_cons]
    rw [anyF_decode hT (Q := fun t => decide (t = x₁)) fun tb t ht => by
          rw [Option.some.inj ht, Option.some.inj hx₁'],
        anyF_decode hT (Q := fun t => decide (t = x₂)) fun tb t ht => by
          rw [Option.some.inj ht, Option.some.inj hx₂']]
  have hcount : Cslib.Complexity.PolynomialEncoding.StreamScan.blocks []
      (fun b => if b then [false] else []) (fun _ => []) (afterFrame w) =
      ((List.replicate (M.count true) ([] : List Bool)).map delimit).flatten := by
    change (undelimitBlocks (afterFrame w)).bind (List.mapM bitDecode) = some M at hM
    obtain ⟨bs, hb, hbm⟩ := Option.bind_eq_some_iff.mp hM
    rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
    have hf := List.mapM_eq_some_iff_forall₂.mp hbm
    clear hw hM hb hbm hmarks
    induction hf with
    | nil => simp
    | @cons p a ps ms hpa _ ih =>
      rw [bool_eq_of_decode hpa]
      simp only [List.map_cons, List.flatten_cons,
        Cslib.Complexity.PolynomialEncoding.StreamScan.blocks_frame] at ih ⊢
      rw [ih]
      cases a <;> simp [List.replicate_succ, delimit]
  have hlt : (!frameLt (afterFrame (afterFrame x))
      (Cslib.Complexity.PolynomialEncoding.StreamScan.blocks []
        (fun b => if b then [false] else []) (fun _ => []) (afterFrame w))) =
      decide (M.count true ≤ K) := by
    simp only [hcount, frameLt, undelimitBlocks_flatten_delimit, List.length_replicate, eK,
      ← decide_not, not_lt]
  simp only [checkRaw, check, hpos, hbounds, hmarks, hlt]

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hBounds : IsPolyTime fun s => equivBoundsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt ((hA.comp hF).comp hF) hF) (polyNatLt ((hA.comp hA).comp hF) hF)
  have he₁ := (hA.comp hF).comp hF
  have he₂ := (hA.comp hF).comp hA
  have hLit₁ : IsPolyTime fun s =>
      anyF (fun x t => decide (decodeNat t = decodeNat x))
        (firstFrame (firstFrame (firstFrame (afterFrame s)))) (firstFrame s) ==
      (afterFrame (firstFrame (firstFrame (afterFrame s)))).headD false :=
    combine (fun a b => a == b)
      (polyAnyF (P := fun x t => decide (decodeNat t = decodeNat x)) (polyNatEq hA hF)
        (he₁.comp hF) hF)
      (polyHead (he₁.comp hA))
  have hLit₂ : IsPolyTime fun s =>
      anyF (fun x t => decide (decodeNat t = decodeNat x))
        (firstFrame (afterFrame (firstFrame (afterFrame s)))) (firstFrame s) ==
      (afterFrame (afterFrame (firstFrame (afterFrame s)))).headD false :=
    combine (fun a b => a == b)
      (polyAnyF (P := fun x t => decide (decodeNat t = decodeNat x)) (polyNatEq hA hF)
        (he₂.comp hF) hF)
      (polyHead (he₂.comp hA))
  have hMark : IsPolyTime fun s =>
      equivMarkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (polyHead (hA.comp hA)) (combine (fun a b => a == b) hLit₁ hLit₂)
  have hN := hX.comp hF
  have hC := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hT := hW.comp hF
  have hM := hW.comp hA
  exact combine Bool.and
    (combine Bool.and
      (combine Bool.and (polyNotB (hK.comp polyIsEmpty)) (polyAllF hBounds hN hC))
      (polyAll2 hMark hT hC hM))
    (polyNotB (polyFrameLt hK
      (hM.comp (Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _))))

/-! ### The certificate is short -/

/-- **The certificate is short.** On any encoding `x` of an instance `(n, C, K)`, a certificate
`(T, M)` with `|T| ≤ 2 |C|`, all entries of `T` below `n`, and `|M| = |C|` encodes in at most
`3 (|x| + 1)²` bits. -/
private theorem length_certificate_le {x : List Bool} {i : EquivalenceDeletionInstance}
    (hx : bitDecode x = some i) {c : Certificate} (hTlen : c.1.length ≤ 2 * i.2.1.length)
    (hTlt : ∀ t ∈ c.1, t < i.1) (hMlen : c.2.length = i.2.1.length) :
    (bitEncode c).length ≤ 3 * (x.length + 1) ^ 2 := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨T, M⟩ := c
  obtain ⟨Np, r, rfl, hNp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Cp, Kp, rfl, hCp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  have en : decodeNat Np = n := Option.some.inj hNp
  dsimp only at hTlen hTlt hMlen ⊢
  have hClen : C.length ≤ Cp.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hCp
  have hnsize : n.size ≤ Np.length + 1 := by
    rw [← en, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le Np
  have hTenc := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le T n.size
    fun t ht => Nat.size_le_size (hTlt t ht).le
  have he : bitEncode (T, M) = delimit (bitEncode T) ++ bitEncode M := rfl
  rw [he]
  simp only [List.length_append, length_delimit, length_bitEncode_bits]
  set X := 2 * Np.length + 1 + (2 * Cp.length + 1 + Kp.length) + 1
  have h₁ : T.length * (2 * n.size + 1) ≤ X * X :=
    Nat.mul_le_mul (by omega) (by omega)
  have hM2 : 3 * M.length ≤ 2 * X := by omega
  have hX3 : 3 ≤ X := by omega
  nlinarith

/-! ### Membership in NP -/

/-- **EQUIVALENCE DELETION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem equivalenceDeletion_mem_NP :
    equivalenceDeletionDec ∈ Cslib.Complexity.NP := by
  classical
  let verify : List Bool × List Bool → Bool := fun q =>
    (bitDecode (α := EquivalenceDeletionInstance) q.1).isSome &&
      (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2
  have polyVerify : IsPolyTime verify := by
    have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    have hX := polyFirstFrame.comp hu
    have hW := polyAfterFrame.comp hu
    have hlit : PolyDecodable (ℕ × Bool) :=
      polyDecodable_prod polyDecodable_nat polyDecodable_bool
    have hinst : PolyDecodable EquivalenceDeletionInstance :=
      polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod hlit hlit)) polyDecodable_nat)
    have hcert : PolyDecodable Certificate :=
      polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list polyDecodable_bool)
    have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
    refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]
  refine ⟨Polynomial.C 3 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := EquivalenceDeletionInstance) x with
  | none =>
    simp [equivalenceDeletionDec, verify, hx]
  | some i =>
    simp only [equivalenceDeletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hok, hTlen, hTlt, hMlen⟩ := check_complete hw hf
      refine ⟨bitEncode c, by simpa using length_certificate_le hx hTlen hTlt hMlen, ?_⟩
      simp [verify, hx, bitDecode_bitEncode, checkRaw_eq hx (bitDecode_bitEncode c), hok]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.EquivalenceDeletion
