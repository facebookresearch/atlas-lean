/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Hits and free variables of the Karp-Luby estimator in polynomial time
-/
module

public import CSLibExt.Complexity.KeyTheorems.KarpLuby.Spec
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Hits and free variables of the Karp-Luby estimator in polynomial time

Two steps of the Karp-Luby estimator are polynomial-time on the canonical bitstring encodings.

* `isPolyTime_hitTerm`: whether a draw is a hit for a term against a list of earlier terms.
  The check is read on the raw encoding with the loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`: on a consistent term, the value the drawn
  assignment gives a variable is the polarity of some literal of the term on that variable, if
  there is one, and otherwise the bit of the draw at that index.
* `isPolyTime_freeVarsUnary`: the number $m - k$ of variables outside a term, in unary, for a bit
  string of length $m$ and a term with $k$ distinct variables. A bounded loop drops one bit of
  the string for each literal whose variable does not occur later in the term.
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.KarpLuby

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.PolyTime (decodeNat_of_decode natBool_fields)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Facts on decoded values -/

-- The bit of a canonical bit string at a binary index, false past its end.
private theorem headD_frameAt_bits (j s : List Bool) :
    (frameAt j (bitEncode s)).headD false = s.getD (decodeNat j) false := by
  have e : bitEncode s = ((s.map bitEncode).map delimit).flatten := rfl
  rw [e]
  clear e
  unfold frameAt
  rw [undelimitBlocks_flatten_delimit]
  dsimp only
  generalize decodeNat j = n
  induction s generalizing n with
  | nil => simp
  | cons b s ih =>
    cases n with
    | zero => rfl
    | succ n => simpa using ih n

private theorem isEmpty_delimit_append (p r : List Bool) : (delimit p ++ r).isEmpty = false := by
  cases p <;> rfl

private theorem afterFrame_encode_tail (U : List Bool) :
    afterFrame (bitEncode U) = bitEncode U.tail := by
  cases U with
  | nil => rfl
  | cons b U => exact afterFrame_delimit [b] (bitEncode U)

/-! ### The hit check on raw encodings -/

-- On a consistent term, the drawn value of a variable is the polarity of any literal of the
-- term on it, if there is one, and otherwise the bit of the draw.
private theorem forcedAssign_eq_of_consistent {C : List (ℕ × Bool)}
    (hC : termConsistent C = true) (s : List Bool) (n : ℕ) :
    forcedAssign C s n = if C.any (fun l => decide (n = l.1)) then
      C.any (fun l => decide (n = l.1) && l.2) else s.getD n false := by
  unfold forcedAssign
  cases h : C.find? (fun l => l.1 == n) with
  | none =>
    have : C.any (fun l => decide (n = l.1)) = false := by
      rw [List.find?_eq_none] at h
      simp only [List.any_eq_false, decide_eq_true_eq]
      intro l hl e
      exact h l hl (by simp [e])
    simp [this]
  | some l =>
    have hl := List.mem_of_find?_eq_some h
    have hn : l.1 = n := by simpa using List.find?_some h
    have h1 : C.any (fun l => decide (n = l.1)) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨l, hl, hn.symm⟩
    simp only [h1, ↓reduceIte]
    unfold termConsistent at hC
    simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hC
    cases hb : l.2 with
    | true =>
      symm
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨l, hl, hn.symm, hb⟩
    | false =>
      symm
      simp only [List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and,
        Bool.not_eq_true]
      intro l' hl' e
      rcases hC l hl l' hl' with h' | h'
      · exact absurd (hn.trans e) h'
      · rw [← h', hb]

-- Two raw literals `δ(v) b` are compatible: different variables or equal polarities.
private def consRaw (l l' : List Bool) : Bool :=
  !decide (decodeNat (firstFrame l) = decodeNat (firstFrame l')) ||
    ((afterFrame l).headD false == (afterFrame l').headD false)

private def consistentRaw (C : List Bool) : Bool :=
  allF (fun c l => allF consRaw l c) C C

-- A raw literal on the variable with binary name `v`.
private def matchRaw (v l : List Bool) : Bool :=
  decide (decodeNat v = decodeNat (firstFrame l))

private def matchPosRaw (v l : List Bool) : Bool :=
  matchRaw v l && (afterFrame l).headD false

-- The drawn value of the variable `v`, on the raw context `δ(C) s`.
private def forcedRaw (ctx v : List Bool) : Bool :=
  if anyF matchRaw v (firstFrame ctx) then anyF matchPosRaw v (firstFrame ctx)
  else (frameAt v (afterFrame ctx)).headD false

private def litSatRaw (ctx l : List Bool) : Bool :=
  forcedRaw ctx (firstFrame l) == (afterFrame l).headD false

private def termUnsatRaw (ctx t : List Bool) : Bool :=
  !allF litSatRaw ctx t

-- The hit check on the raw triple `δ(δ(π) C) s`.
private def hitRaw (z : List Bool) : Bool :=
  consistentRaw (afterFrame (firstFrame z)) &&
    allF termUnsatRaw (delimit (afterFrame (firstFrame z)) ++ afterFrame z)
      (firstFrame (firstFrame z))

private theorem consRaw_eq {p q : List Bool} {l l' : ℕ × Bool} (hp : bitDecode p = some l)
    (hq : bitDecode q = some l') : consRaw p q = (l.1 != l'.1 || l.2 == l'.2) := by
  obtain ⟨h1, h2⟩ := natBool_fields hp
  obtain ⟨h3, h4⟩ := natBool_fields hq
  simp only [consRaw, h1, h2, h3, h4]
  rcases Decidable.em (l.1 = l'.1) with e | e <;> simp [e]

private theorem consistentRaw_eq {Cb : List Bool} {C : List (ℕ × Bool)}
    (hC : bitDecode Cb = some C) : consistentRaw Cb = termConsistent C := by
  unfold consistentRaw termConsistent
  exact allF_decode (P := fun c l => allF consRaw l c)
    (Q := fun l => C.all fun l' => l.1 != l'.1 || l.2 == l'.2) hC
    (fun p l hp => allF_decode (Q := fun l' => l.1 != l'.1 || l.2 == l'.2) hC
      (fun q l' hq => consRaw_eq hp hq))

private theorem forcedRaw_eq {Cb : List Bool} {C : List (ℕ × Bool)}
    (hC : bitDecode Cb = some C) (hcons : termConsistent C = true) (s v : List Bool) :
    forcedRaw (delimit Cb ++ bitEncode s) v = forcedAssign C s (decodeNat v) := by
  have hm : anyF matchRaw v Cb = C.any (fun l => decide (decodeNat v = l.1)) :=
    anyF_decode hC (fun p l hp => by simp only [matchRaw, (natBool_fields hp).1])
  have hmp : anyF matchPosRaw v Cb = C.any (fun l => decide (decodeNat v = l.1) && l.2) :=
    anyF_decode hC (fun p l hp => by
      simp only [matchPosRaw, matchRaw, (natBool_fields hp).1, (natBool_fields hp).2])
  rw [forcedAssign_eq_of_consistent hcons]
  simp only [forcedRaw, firstFrame_delimit, afterFrame_delimit, headD_frameAt_bits, hm, hmp]

private theorem termUnsatRaw_eq {Cb : List Bool} {C : List (ℕ × Bool)}
    (hC : bitDecode Cb = some C) (hcons : termConsistent C = true) (s : List Bool)
    {t : List Bool} {C' : List (ℕ × Bool)} (ht : bitDecode t = some C') :
    termUnsatRaw (delimit Cb ++ bitEncode s) t = !termSat (forcedAssign C s) C' := by
  unfold termUnsatRaw termSat
  rw [allF_decode (Q := fun l => forcedAssign C s l.1 == l.2) ht (fun p l hp => by
    simp only [litSatRaw, forcedRaw_eq hC hcons, (natBool_fields hp).1, (natBool_fields hp).2])]

private theorem hitRaw_eq (π : List (List (ℕ × Bool))) (C : List (ℕ × Bool)) (s : List Bool) :
    hitRaw (bitEncode ((π, C), s)) = KarpLuby.hitTerm π C s := by
  have e : bitEncode ((π, C), s) =
      delimit (delimit (bitEncode π) ++ bitEncode C) ++ bitEncode s := rfl
  rw [e]
  simp only [hitRaw, firstFrame_delimit, afterFrame_delimit]
  rw [consistentRaw_eq (bitDecode_bitEncode C)]
  unfold KarpLuby.hitTerm
  cases hcons : termConsistent C with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    exact allF_decode (Q := fun C' => !termSat (forcedAssign C s) C') (bitDecode_bitEncode π)
      (fun t C' ht => termUnsatRaw_eq (bitDecode_bitEncode C) hcons s ht)

private theorem polyHitRaw : IsPolyTime hitRaw := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hCons : IsPolyTime fun s => consRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hF.comp hF) (hA.comp hF)))
      (combine (fun a b => a == b) (polyHead (hF.comp hA)) (polyHead (hA.comp hA)))
  have hRow : IsPolyTime fun s => allF consRaw (afterFrame s) (firstFrame s) :=
    polyAllF hCons hA hF
  have hMatch : IsPolyTime fun s => matchRaw (firstFrame s) (afterFrame s) :=
    polyNatEq hF (hA.comp hF)
  have hMatchPos : IsPolyTime fun s => matchPosRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and hMatch (polyHead (hA.comp hA))
  have hForced : IsPolyTime fun s => forcedRaw (firstFrame s) (firstFrame (afterFrame s)) :=
    polyIteB (polyAnyF hMatch (hA.comp hF) (hF.comp hF))
      (polyAnyF hMatchPos (hA.comp hF) (hF.comp hF))
      (polyHead (polyFrameAt (hA.comp hF) (hF.comp hA)))
  have hLit : IsPolyTime fun s => litSatRaw (firstFrame s) (afterFrame s) :=
    combine (fun a b => a == b) hForced (polyHead (hA.comp hA))
  have hTerm : IsPolyTime fun s => termUnsatRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyAllF hLit hF hA)
  exact combine Bool.and
    (polyAllF (P := fun c l => allF consRaw l c) hRow (hF.comp hA) (hF.comp hA))
    (polyAllF hTerm (polyPack (hF.comp hA) hA) (hF.comp hF))

/-- **The Karp-Luby hit check is polynomial-time.** A literal is a pair $(v, b)$ of a natural
number $v$ and a Boolean $b$, and a term is a list of literals. For a list of terms $\pi$, a
term $C$ and a bit string $s$, let $h(\pi, C, s)$ be $\mathrm{true}$ exactly when no variable
occurs in $C$ with both polarities and no term of $\pi$ is satisfied by the assignment that
gives each variable $v$ the polarity of the first literal of $C$ on $v$, if there is one, and
otherwise the bit of $s$ at position $v$ ($\mathrm{false}$ if $s$ has at most $v$ bits). Then
$((\pi, C), s) \mapsto h(\pi, C, s)$ is polynomial-time computable with respect to the
canonical bitstring encodings.

Source: derived here. -/
theorem isPolyTime_hitTerm :
    IsPolyTime (fun z : (List (List (ℕ × Bool)) × List (ℕ × Bool)) × List Bool =>
      KarpLuby.hitTerm z.1.1 z.1.2 z.2) :=
  polyFromRaw polyHitRaw (fun z => by
    obtain ⟨⟨π, C⟩, s⟩ := z
    exact hitRaw_eq π C s)

/-! ### The number of free variables in unary -/

-- One step of the loop on a term and a bit string: drop the first literal, and drop one bit
-- unless the variable of that literal occurs later in the term.
private def fvT : List (ℕ × Bool) × List Bool → List (ℕ × Bool) × List Bool
  | ([], U) => ([], U)
  | (l :: r, U) => (r, if r.any (fun l' => decide (l.1 = l'.1)) then U else U.tail)

private theorem termVars_cons (l : ℕ × Bool) (r : List (ℕ × Bool)) :
    termVars (l :: r) =
      if r.any (fun l' => decide (l.1 = l'.1)) then termVars r else termVars r + 1 := by
  unfold termVars
  by_cases h : l.1 ∈ r.map Prod.fst
  · have h' : r.any (fun l' => decide (l.1 = l'.1)) = true := by
      simp only [List.mem_map] at h
      obtain ⟨a, ha, e⟩ := h
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨a, ha, e.symm⟩
    simp [h', List.dedup_cons_of_mem h]
  · have h' : r.any (fun l' => decide (l.1 = l'.1)) = false := by
      simp only [List.any_eq_false, decide_eq_true_eq]
      intro a ha e
      exact h (List.mem_map.mpr ⟨a, ha, e.symm⟩)
    simp [h', List.dedup_cons_of_notMem h]

private theorem fvT_iterate : ∀ (n : ℕ) (C : List (ℕ × Bool)) (U : List Bool), C.length ≤ n →
    fvT^[n] (C, U) = ([], U.drop (termVars C))
  | 0, [], U, _ => by simp [termVars]
  | n + 1, [], U, _ => by
    rw [Function.iterate_succ_apply]
    exact fvT_iterate n [] U (by simp)
  | n + 1, l :: r, U, h => by
    rw [Function.iterate_succ_apply]
    simp only [fvT]
    rw [fvT_iterate n r _ (by simpa using h), termVars_cons]
    split_ifs
    · rfl
    · simp [List.drop_tail]

-- The loop step on the raw state `δ(C) U`.
private def fvStep (st : List Bool) : List Bool :=
  delimit (afterFrame (firstFrame st)) ++
    if (firstFrame st).isEmpty ||
        anyF matchRaw (firstFrame (firstFrame (firstFrame st))) (afterFrame (firstFrame st))
    then afterFrame st else afterFrame (afterFrame st)

private theorem fvStep_encode (x : List (ℕ × Bool) × List Bool) :
    fvStep (bitEncode x) = bitEncode (fvT x) := by
  obtain ⟨C, U⟩ := x
  cases C with
  | nil =>
    have e : bitEncode (([] : List (ℕ × Bool)), U) = delimit [] ++ bitEncode U := rfl
    rw [e]
    simp only [fvStep, firstFrame_delimit, afterFrame_delimit]
    rfl
  | cons l r =>
    obtain ⟨v, b⟩ := l
    have e1 : bitEncode ((v, b) :: r, U) =
        delimit (delimit (delimit (encodeNat v) ++ [b]) ++ bitEncode r) ++ bitEncode U := rfl
    have e2 : bitEncode (fvT ((v, b) :: r, U)) = delimit (bitEncode r) ++
        bitEncode (if r.any (fun l' => decide (v = l'.1)) then U else U.tail) := rfl
    have hm : anyF matchRaw (encodeNat v) (bitEncode r) =
        r.any (fun l' => decide (v = l'.1)) :=
      anyF_decode (bitDecode_bitEncode r) (fun p l' hp => by
        simp only [matchRaw, decode_encodeNat, (natBool_fields hp).1])
    rw [e1, e2]
    simp only [fvStep, firstFrame_delimit, afterFrame_delimit, isEmpty_delimit_append,
      Bool.false_or, hm]
    split_ifs
    · rfl
    · rw [afterFrame_encode_tail]

private theorem fvStep_iterate (n : ℕ) (x : List (ℕ × Bool) × List Bool) :
    fvStep^[n] (bitEncode x) = bitEncode (fvT^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, fvStep_encode, ih]

private theorem length_fvStep (st : List Bool) : (fvStep st).length ≤ st.length + 1 := by
  have h1 := length_frames st
  have h2 := length_afterFrame_le (firstFrame st)
  have h3 := length_afterFrame_le (afterFrame st)
  simp only [fvStep, List.length_append, length_delimit]
  split <;> omega

private theorem polyFvStep : IsPolyTime fvStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hMatch : IsPolyTime fun s => matchRaw (firstFrame s) (afterFrame s) :=
    polyNatEq hF (hA.comp hF)
  have hg := combine Bool.or (hF.comp polyIsEmpty)
    (polyAnyF hMatch ((hF.comp hF).comp hF) (hF.comp hA))
  exact polyPack (hF.comp hA) (polyIte hg hA (hA.comp hA))

-- The raw initial state `δ(C) u` from the raw pair `δ(u) C`.
private def fvInit (z : List Bool) : List Bool := delimit (afterFrame z) ++ firstFrame z

private def fvRaw (z : List Bool) : List Bool :=
  marks [true, true, false] (afterFrame (fvStep^[(bitEncode (fvInit z)).length + 1] (fvInit z)))

private theorem polyFvRaw : IsPolyTime fvRaw := by
  have hinit : IsPolyTime fvInit := polyPack polyAfterFrame polyFirstFrame
  have hiter := IsPolyTime.iterate polyFvStep 3 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_fvStep t
    omega)
  have hmarks : IsPolyTime (marks [true, true, false]) := polyBlocks _ _ _
  exact (hinit.comp hiter).comp (polyAfterFrame.comp hmarks)

private theorem fvRaw_eq (u : List Bool) (C : List (ℕ × Bool)) :
    fvRaw (bitEncode (u, C)) = bitEncode (List.replicate (u.length - termVars C) true) := by
  have e : bitEncode (u, C) = delimit (bitEncode u) ++ bitEncode C := rfl
  have hi : fvInit (bitEncode (u, C)) = bitEncode (C, u) := by
    rw [e]
    simp only [fvInit, firstFrame_delimit, afterFrame_delimit]
    rfl
  have hlen : C.length ≤ (bitEncode (bitEncode (C, u))).length + 1 := by
    have h1 := length_le_length_flatten_delimit (C.map bitEncode)
    have e' : bitEncode (C, u) =
        delimit (((C.map bitEncode).map delimit).flatten) ++ bitEncode u := rfl
    rw [length_bitEncode_bits, e']
    simp only [List.length_append, length_delimit, List.length_map] at h1 ⊢
    omega
  simp only [fvRaw, hi, fvStep_iterate, fvT_iterate _ C u hlen]
  have e2 : bitEncode (([] : List (ℕ × Bool)), u.drop (termVars C)) =
      delimit [] ++ (((u.drop (termVars C)).map bitEncode).map delimit).flatten := rfl
  have e3 : bitEncode (List.replicate (u.length - termVars C) true) =
      (((List.replicate (u.length - termVars C) true).map bitEncode).map delimit).flatten := rfl
  rw [e2, e3, afterFrame_delimit, marks_frames]
  simp only [List.length_map, List.length_drop, List.map_replicate]
  rfl

/-- **The number of free variables of a term, in unary, is polynomial-time.** A literal is a
pair $(v, b)$ of a natural number $v$ and a Boolean $b$, and a term is a list of literals. For a
bit string $u$ of length $m$ and a term $C$ whose literals mention $k$ distinct variables, the
map $(u, C) \mapsto \mathrm{true}^{m \mathbin{\dot-} k}$, the string of $m - k$ bits
$\mathrm{true}$ (empty when $k \ge m$), is polynomial-time computable with respect to the
canonical bitstring encodings.

Source: derived here. -/
theorem isPolyTime_freeVarsUnary :
    IsPolyTime (fun z : List Bool × List (ℕ × Bool) =>
      List.replicate (z.1.length - termVars z.2) true) :=
  polyEncoded polyFvRaw (fun z => by
    obtain ⟨u, C⟩ := z
    exact fvRaw_eq u C)

end MetaMathlibExt.Complexity.KeyTheorems.KarpLuby
