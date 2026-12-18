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

A certificate for an instance `(n, C, K)` gives the list `T` of the true variables and one bit
per equivalence of `C`, `true` for the kept ones. Only variables that occur in `C` need to be
listed, so the certificate stays short when `n` is large. `check` asks that the instance is well
formed, that there is one bit per equivalence, that every kept equivalence is satisfied when
exactly the variables of `T` are true, and that at most `K` bits are `false`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with an
  assignment of the `n` variables and a sublist of `C` that omits at most `K` equivalences, all
  satisfied; and a well-formed yes-instance passes the certificate `certOf` of its assignment,
  which keeps the equivalences that the assignment satisfies. The certificate has at most
  `16 (|x| + 1)²` bits on an encoding `x` (`length_certOf_le`).
* `verify`: the check on bit strings, read on the raw input with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`. The `false` bits are counted by a finite-state
  scan that writes one empty frame for each of them, and `frameLt` compares their number with the
  binary bound `K`. `checkRaw_eq` relates the raw check to `check`, and `polyVerify` says that it
  is polynomial-time.
* `equivalenceDeletion_mem_NP`: EQUIVALENCE DELETION belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EquivalenceDeletion

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

-- A certificate: the true variables, and one bit per equivalence, `true` for the kept ones.
private abbrev Certificate := List ℕ × List Bool

-- The value of a literal when exactly the variables of `T` are true.
private def litTrue (T : List ℕ) (l : ℕ × Bool) : Bool := decide (l.1 ∈ T) == l.2

-- The equivalence `e` is satisfied when exactly the variables of `T` are true.
private def equivOk (T : List ℕ) (e : (ℕ × Bool) × (ℕ × Bool)) : Bool :=
  litTrue T e.1 == litTrue T e.2

-- The check of a certificate against a decoded instance.
private def check (i : EquivalenceDeletionInstance) (c : Certificate) : Bool :=
  i.2.1.all (fun e => decide (e.1.1 < i.1) && decide (e.2.1 < i.1)) && decide (0 < i.2.2) &&
    (decide (i.2.1.length = c.2.length) &&
      (i.2.1.zip c.2).all fun p => !p.2 || equivOk c.1 p.1) &&
    !decide (i.2.2 < (c.2.filter (!·)).length)

-- The entries of `as` whose bit in `bs` is `true`.
private def keepOf {α : Type} : List α → List Bool → List α
  | a :: as, b :: bs => if b then a :: keepOf as bs else keepOf as bs
  | _, _ => []

private theorem keepOf_sublist {α : Type} :
    ∀ (as : List α) (bs : List Bool), (keepOf as bs).Sublist as
  | [], _ => by simp [keepOf]
  | _ :: _, [] => by simp [keepOf]
  | a :: as, b :: bs => by
    cases b
    · simpa [keepOf] using (keepOf_sublist as bs).cons a
    · simpa [keepOf] using (keepOf_sublist as bs).cons_cons a

private theorem length_keepOf {α : Type} :
    ∀ (as : List α) (bs : List Bool), as.length = bs.length →
      as.length = (keepOf as bs).length + (bs.filter (!·)).length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
    have ih := length_keepOf as bs (by simpa using h)
    cases b <;> simp [keepOf, ih] <;> omega

private theorem mem_keepOf {α : Type} {e : α} :
    ∀ {as : List α} {bs : List Bool}, e ∈ keepOf as bs → (e, true) ∈ as.zip bs
  | [], _, h => by simp [keepOf] at h
  | _ :: _, [], h => by simp [keepOf] at h
  | a :: as, b :: bs, h => by
    rw [List.zip_cons_cons]
    cases b
    · simp only [keepOf, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (mem_keepOf h)
    · simp only [keepOf, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_keepOf h)

-- When exactly the variables of `T` are true among the first `n`, a literal over a variable
-- below `n` is satisfied exactly when `litTrue` says so.
private theorem satisfies_iff {T : List ℕ} {n : ℕ} {l : ℕ × Bool} (hl : l.1 < n) :
    Cslib.Logic.LegacyPL.CNFLiteral.Satisfies
        (fun x => (List.ofFn fun y : Fin n => decide (y.1 ∈ T)).getD x false) l ↔
      litTrue T l = true := by
  obtain ⟨x, b⟩ := l
  simp only at hl
  rw [Cslib.Logic.LegacyPL.CNFLiteral.satisfies_def, List.getD_eq_getElem _ _ (by simpa using hl),
    List.getElem_ofFn, litTrue, beq_iff_eq]

-- A passing certificate gives a well-formed instance with an assignment and a sublist of the
-- equivalences that omits at most `K` of them, all satisfied.
private theorem check_sound {i : EquivalenceDeletionInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ EquivalenceDeletionFeasible i := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨T, mask⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true] at h
  obtain ⟨⟨⟨hC, hK⟩, hlen, hkept⟩, hcount⟩ := h
  have hC' : ∀ e ∈ C, e.1.1 < n ∧ e.2.1 < n := fun e he => by simpa using hC e he
  refine ⟨⟨hC', hK⟩, List.ofFn fun y : Fin n => decide (y.1 ∈ T), by simp, keepOf C mask,
    keepOf_sublist C mask, ?_, fun e he => ?_⟩
  · have := length_keepOf C mask hlen
    change C.length ≤ (keepOf C mask).length + K
    omega
  · have hz := mem_keepOf he
    have hok := hkept _ hz
    obtain ⟨h1, h2⟩ := hC' e (List.of_mem_zip hz).1
    simp only [Bool.not_true, Bool.false_or, equivOk, beq_iff_eq] at hok
    rw [EquivSatisfied, satisfies_iff h1, satisfies_iff h2, hok]

-- The true variables of `assign` among the variables of the equivalences `C`.
private def trueVars (C : List ((ℕ × Bool) × (ℕ × Bool))) (assign : List Bool) : List ℕ :=
  (C.flatMap fun e => [e.1.1, e.2.1]).filter fun x => assign.getD x false

-- The certificate of an assignment: its true variables, and the equivalences it satisfies.
private def certOf (C : List ((ℕ × Bool) × (ℕ × Bool))) (assign : List Bool) : Certificate :=
  (trueVars C assign, C.map (equivOk (trueVars C assign)))

-- On the equivalences of `C`, `equivOk` with the true variables of `assign` is satisfaction
-- under `assign`.
private theorem equivOk_trueVars_iff {C : List ((ℕ × Bool) × (ℕ × Bool))} {assign : List Bool}
    {e : (ℕ × Bool) × (ℕ × Bool)} (he : e ∈ C) :
    equivOk (trueVars C assign) e = true ↔ EquivSatisfied (fun x => assign.getD x false) e := by
  have hmem : ∀ x ∈ C.flatMap (fun e => [e.1.1, e.2.1]),
      decide (x ∈ trueVars C assign) = assign.getD x false := by
    intro x hx
    simp only [trueVars, List.mem_filter, hx, true_and]
    cases assign.getD x false <;> rfl
  have h1 := hmem e.1.1 (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
  have h2 := hmem e.2.1 (List.mem_flatMap.mpr ⟨e, he, by simp⟩)
  obtain ⟨⟨x₁, b₁⟩, ⟨x₂, b₂⟩⟩ := e
  simp only at h1 h2
  simp only [equivOk, litTrue, h1, h2, EquivSatisfied,
    Cslib.Logic.LegacyPL.CNFLiteral.satisfies_def]
  cases assign.getD x₁ false <;> cases assign.getD x₂ false <;> cases b₁ <;> cases b₂ <;> decide

-- A well-formed instance with an assignment and a sublist of the equivalences that omits at most
-- `K` of them, all satisfied, passes the certificate of the assignment.
private theorem check_complete {i : EquivalenceDeletionInstance} (hw : WellFormed i)
    {assign : List Bool} {kept : List ((ℕ × Bool) × (ℕ × Bool))} (hsub : kept.Sublist i.2.1)
    (hlen : i.2.1.length ≤ kept.length + i.2.2)
    (hsat : ∀ e ∈ kept, EquivSatisfied (fun x => assign.getD x false) e) :
    check i (certOf i.2.1 assign) = true := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨hC, hK⟩ := hw
  dsimp only at hsub hlen hsat hC hK
  set T := trueVars C assign with hT
  have hcount : ((C.map (equivOk T)).filter (!·)).length ≤ K := by
    have h1 : ((C.map (equivOk T)).filter (!·)).length = C.countP fun e => !equivOk T e := by
      rw [List.filter_map, List.length_map, List.countP_eq_length_filter]
      rfl
    have h2 : kept.countP (equivOk T) = kept.length :=
      List.countP_eq_length.mpr fun e he => (equivOk_trueVars_iff (hsub.subset he)).mpr (hsat e he)
    have h3 := hsub.countP_le (p := equivOk T)
    have h4 := List.length_eq_countP_add_countP (equivOk T) (l := C)
    have h5 : (C.countP fun e => decide ¬equivOk T e = true) = C.countP fun e => !equivOk T e :=
      List.countP_congr fun e _ => by cases equivOk T e <;> rfl
    omega
  simp only [check, certOf, ← hT, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.length_map]
  refine ⟨⟨⟨fun e he => by simpa using hC e he, hK⟩, trivial, fun p hp => ?_⟩, hcount⟩
  rw [← List.map_prod_left_eq_zip, List.mem_map] at hp
  obtain ⟨e, -, rfl⟩ := hp
  cases equivOk T e <;> rfl

/-! ### The check on raw bit strings -/

-- An equivalence `e`, read on `delimit N ++ e`: both of its variables are below `N`.
private def varsOkRaw (N e : List Bool) : Bool :=
  decide (decodeNat (firstFrame (firstFrame e)) < decodeNat N) &&
    decide (decodeNat (firstFrame (afterFrame e)) < decodeNat N)

-- A true variable `t` equal to the variable `v`, read on `delimit v ++ t`.
private def eqRaw (v t : List Bool) : Bool := decide (decodeNat t = decodeNat v)

-- The value of a literal `l`, read on the true variables `T` and `l`.
private def litRaw (T l : List Bool) : Bool :=
  anyF eqRaw (firstFrame l) T == (afterFrame l).headD false

-- An equivalence `e` with its bit `b`, read on `delimit T ++ delimit e ++ b`.
private def keptOkRaw (T e b : List Bool) : Bool :=
  !b.headD false || (litRaw T (firstFrame e) == litRaw T (afterFrame e))

-- One transition of the scan that writes one empty frame for each `false` entry of a raw list of
-- Booleans, whose frames are `true, b, false`.
private def falseStep : Option (Option Bool) → Bool → Option (Option Bool) × List Bool
  | none, _ => (some none, [])
  | some none, b => (some (some b), [])
  | some (some b), _ => (none, if b then [] else [false])

private def falseFrames : List Bool → List Bool := scan falseStep (fun _ => []) none

-- The check on a raw instance `x` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  allF varsOkRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    all2 keptOkRaw (firstFrame w) (firstFrame (afterFrame x)) (afterFrame w) &&
    !frameLt (afterFrame (afterFrame x)) (falseFrames (afterFrame w))

-- The verifier: the instance and the certificate decode, and the check passes.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := EquivalenceDeletionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_of_decode {p : List Bool} {n : ℕ} (h : bitDecode (α := ℕ) p = some n) :
    decodeNat p = n :=
  Option.some.inj h

private theorem isEmpty_eq (p : List Bool) : p.isEmpty = !decide (0 < decodeNat p) := by
  cases p with
  | nil => rfl
  | cons b p =>
    have : decodeNat (b :: p) ≠ 0 := fun h => by simpa using (decodeNat_eq_zero_iff _).mp h
    simp only [List.isEmpty_cons, Nat.pos_iff_ne_zero, ne_eq, this, not_false_eq_true,
      decide_true, Bool.not_true]

private theorem varsOkRaw_eq (N e : List Bool) {x : (ℕ × Bool) × (ℕ × Bool)}
    (he : bitDecode e = some x) :
    varsOkRaw N e = (decide (x.1.1 < decodeNat N) && decide (x.2.1 < decodeNat N)) := by
  obtain ⟨⟨x₁, b₁⟩, ⟨x₂, b₂⟩⟩ := x
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  obtain ⟨hx₁, -⟩ := decode_pair_fields h₁
  obtain ⟨hx₂, -⟩ := decode_pair_fields h₂
  simp only [varsOkRaw, decodeNat_of_decode hx₁, decodeNat_of_decode hx₂]

private theorem litRaw_eq {Tr : List Bool} {T : List ℕ} (hT : bitDecode Tr = some T)
    {l : List Bool} {y : ℕ × Bool} (hl : bitDecode l = some y) : litRaw Tr l = litTrue T y := by
  obtain ⟨x, b⟩ := y
  obtain ⟨hx, hb⟩ := decode_pair_fields hl
  rw [litRaw, anyF_decode hT (Q := fun t => decide (t = x)) (fun t a ht => by
    rw [eqRaw, decodeNat_of_decode ht, decodeNat_of_decode hx]), bool_eq_of_decode hb,
    List.headD_cons, litTrue]
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  simp

private theorem keptOkRaw_eq {Tr : List Bool} {T : List ℕ} (hT : bitDecode Tr = some T)
    {e bb : List Bool} {x : (ℕ × Bool) × (ℕ × Bool)} {b : Bool} (he : bitDecode e = some x)
    (hb : bitDecode bb = some b) : keptOkRaw Tr e bb = (!b || equivOk T x) := by
  obtain ⟨y₁, y₂⟩ := x
  obtain ⟨h₁, h₂⟩ := decode_pair_fields he
  rw [keptOkRaw, bool_eq_of_decode hb, List.headD_cons, litRaw_eq hT h₁, litRaw_eq hT h₂]
  rfl

private theorem falseFrames_frames : ∀ bs : List Bool,
    falseFrames (bs.map fun b => delimit [b]).flatten =
      (((bs.filter (!·)).map fun _ => ([] : List Bool)).map delimit).flatten
  | [] => rfl
  | b :: bs => by
    have ih := falseFrames_frames bs
    unfold falseFrames at ih ⊢
    simp only [delimit, List.map_cons, List.flatten_cons] at ih ⊢
    cases b
    · simp only [scan, falseStep, ih, List.filter_cons, Bool.not_false, ↓reduceIte, List.map_cons,
        List.flatten_cons, List.nil_append, List.cons_append]
      rfl
    · simp [scan, falseStep, ih]

-- A raw list of Booleans that decodes is the frames of its entries.
private theorem bools_of_decode {r : List Bool} {bs : List Bool}
    (h : bitDecode (α := List Bool) r = some bs) : r = (bs.map fun b => delimit [b]).flatten := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some bs at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  rw [blocks_decode_sound hps]
  clear h hps hm
  induction hf with
  | nil => rfl
  | cons hp _ ih => simp [bool_eq_of_decode hp, ih]

private theorem frameLt_falseFrames (K : List Bool) {r : List Bool} {bs : List Bool}
    (h : bitDecode (α := List Bool) r = some bs) :
    frameLt K (falseFrames r) = decide (decodeNat K < (bs.filter (!·)).length) := by
  rw [bools_of_decode h, falseFrames_frames, frameLt, undelimitBlocks_flatten_delimit]
  simp

-- On a decoded instance and certificate, the raw check is the check.
private theorem checkRaw_eq {x w : List Bool} {i : EquivalenceDeletionInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨T, mask⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hT, hM⟩ := decode_pair_fields hw
  rw [checkRaw, check, allF_decode hC (fun e y he => varsOkRaw_eq _ e he),
    all2_decode (Q := fun e b => !b || equivOk T e) hC hM
      (fun e bb y b he hb => keptOkRaw_eq hT he hb),
    frameLt_falseFrames _ hM, isEmpty_eq, decodeNat_of_decode hN, decodeNat_of_decode hK,
    Bool.not_not]

private theorem verify_of_decode {x w : List Bool} {i : EquivalenceDeletionInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := EquivalenceDeletionInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hVars : IsPolyTime fun s => varsOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt ((hA.comp hF).comp hF) hF) (polyNatLt ((hA.comp hA).comp hF) hF)
  have hEq : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hLit {T l : List Bool → List Bool} (hT : IsPolyTime T) (hl : IsPolyTime l) :
      IsPolyTime fun s => litRaw (T s) (l s) :=
    combine (· == ·) (polyAnyF hEq (hl.comp hF) hT) (polyHead (hl.comp hA))
  have hKept : IsPolyTime fun s =>
      keptOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNotB (polyHead (hA.comp hA)))
      (combine (· == ·) (hLit hF ((hA.comp hF).comp hF)) (hLit hF ((hA.comp hF).comp hA)))
  have hN := hX.comp hF
  have hC := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hT := hW.comp hF
  have hM := hW.comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyAllF hVars hN hC) (polyNotB (hK.comp polyIsEmpty)))
    (polyAll2 hKept hT hC hM))
    (polyNotB (polyFrameLt hK (hM.comp (polyScan falseStep (fun _ => []) none))))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable EquivalenceDeletionInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod
        (polyDecodable_prod polyDecodable_nat polyDecodable_bool)
        (polyDecodable_prod polyDecodable_nat polyDecodable_bool))) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_bool)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- On an encoding `x` of an instance, there are at most `|x|` equivalences and `n` has at most
-- `|x| + 1` bits.
private theorem raw_bounds {x : List Bool} {i : EquivalenceDeletionInstance}
    (hx : bitDecode x = some i) : i.2.1.length ≤ x.length ∧ i.1.size ≤ x.length + 1 := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨Np, r, rfl, hNp, hr⟩ := decoded_pair_parts hx
  have hC := decoded_fst_list_length_le hr
  have hn := size_decodeNat_le Np
  rw [decodeNat_of_decode hNp] at hn
  simp only [List.length_append, length_delimit]
  omega

-- The certificate of an assignment has at most `16 (|x| + 1)²` bits on an encoding `x` of a
-- well-formed instance.
private theorem length_certOf_le {x : List Bool} {i : EquivalenceDeletionInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (assign : List Bool) :
    (bitEncode (certOf i.2.1 assign)).length ≤ 16 * (x.length + 1) ^ 2 := by
  obtain ⟨hC, hn⟩ := raw_bounds hx
  have hTlen : (trueVars i.2.1 assign).length ≤ 2 * x.length := by
    have h₁ := List.length_filter_le (fun x => assign.getD x false)
      (i.2.1.flatMap fun e => [e.1.1, e.2.1])
    have h₂ : ∀ C : List ((ℕ × Bool) × (ℕ × Bool)),
        (C.flatMap fun e => [e.1.1, e.2.1]).length = 2 * C.length := by
      intro C
      induction C with
      | nil => rfl
      | cons e C ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
    have := h₂ i.2.1
    rw [trueVars]
    omega
  have hTsize : ∀ t ∈ trueVars i.2.1 assign, t.size ≤ x.length + 1 := by
    intro t ht
    simp only [trueVars, List.mem_filter, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    obtain ⟨⟨e, he, rfl | rfl⟩, -⟩ := ht
    · exact (Nat.size_le_size (hw.1 e he).1.le).trans hn
    · exact (Nat.size_le_size (hw.1 e he).2.le).trans hn
  have hT := list_nat_encode_length_le _ _ hTsize
  have hM := length_bitEncode_bits (i.2.1.map (equivOk (trueVars i.2.1 assign)))
  rw [List.length_map] at hM
  change (delimit (bitEncode (trueVars i.2.1 assign)) ++
    bitEncode (i.2.1.map (equivOk (trueVars i.2.1 assign)))).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₁ : (trueVars i.2.1 assign).length * (2 * (x.length + 1) + 1) ≤
      2 * x.length * (2 * (x.length + 1) + 1) := Nat.mul_le_mul_right _ hTlen
  nlinarith

/-- **EQUIVALENCE DELETION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem equivalenceDeletion_mem_NP :
    equivalenceDeletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := EquivalenceDeletionInstance) x with
  | none =>
    simp [equivalenceDeletionDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [equivalenceDeletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, assign, -, kept, hsub, hlen, hsat⟩
      refine ⟨bitEncode (certOf i.2.1 assign), ?_, ?_⟩
      · simpa using length_certOf_le hx hw assign
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hsub hlen hsat
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.EquivalenceDeletion
