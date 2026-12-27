/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Fintype.Fin

/-!
# PRECEDENCE CONSTRAINED SCHEDULING belongs to NP

The problem and its encoding are those of
`CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingDefs`, which also gives its sources.
For an instance with `n` tasks, `m` processors, the list `L` of pairs and the deadline `D`, a
certificate is a pair of lists: the start time `σ(t)` of each task `t`, in task order, and a list
that, when `m < n`, has `m` entries (only its length is read). The check `check i c` asks that
every listed length is `1`, that `0 < m` and `0 < D`, that every listed pair names two different
tasks, that `(a, d)` is listed whenever `(a, b)` and `(b, d)` are, that there are `n` start times,
all below `D`, that `σ(a) < σ(b)` for every listed pair `(a, b)`, and, when `m < n`, that the
second list has `m` entries and that no start time is shared by more than `m` tasks. With unit
lengths, the tasks running at time `u` are those that start at `u`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  feasible schedule, and a well-formed instance with a feasible schedule `σ` passes the
  certificate of `σ`, which has at most `5 (|x| + 1)²` bits on an encoding `x`
  (`length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and, on the normalized start times,
  the frame-multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`
  (`polyVerify`); `checkRaw_eq` relates it to `check`.
* `precedenceConstrainedScheduling_mem_NP`: PRECEDENCE CONSTRAINED SCHEDULING belongs to NP.

The layout of the proof (a check on decoded instances with its soundness, completeness and length
bound, its raw form `checkRaw`, `checkRaw_eq`, `verify`, `polyCheckRaw`, `polyVerify` and the final
argument) is adapted from `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- The certificate: the start time of each task, in task order, and a list whose length is
compared with the number of processors when there are fewer processors than tasks. -/
private abbrev Certificate := List ℕ × List ℕ

/-- The pair `(a, b)` names two different tasks below `n`: `a < n`, `b < n` and `a ≠ b`. -/
private def pairOk (n : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.1 < n) && decide (p.2 < n) && !decide (p.1 = p.2)

/-- The pairs `p = (a, b)` and `q = (b', d)` have `b ≠ b'`, or `(a, d)` is in `L`. -/
private def composeOk (L : List (ℕ × ℕ)) (p q : ℕ × ℕ) : Bool :=
  !decide (p.2 = q.1) || L.any fun r => decide (r.1 = p.1) && decide (r.2 = q.2)

/-- The check of a certificate `(s, c)` against a decoded instance `(l, m, L, D)` with `n` tasks:
every length is `1`, `0 < m`, every listed pair names two different tasks, `(a, d)` is listed
whenever `(a, b)` and `(b, d)` are, `0 < D`, `s` lists `n` start times, all below `D`, the start
times increase along every listed pair, and, if `m < n`, `c` has `m` entries and no start time
occurs more than `m` times in `s`. -/
private def check (i : PrecedenceConstrainedSchedulingInstance) (c : Certificate) : Bool :=
  i.1.all (fun l => decide (l = 1)) && decide (0 < i.2.1) && i.2.2.1.all (pairOk i.1.length) &&
    (i.2.2.1.all fun p => i.2.2.1.all (composeOk i.2.2.1 p)) && decide (0 < i.2.2.2) &&
    (decide (i.1.length = c.1.length) && (i.1.zip c.1).all fun p => decide (p.2 < i.2.2.2)) &&
    i.2.2.1.all (fun p => decide (c.1.getD p.1 0 < c.1.getD p.2 0)) &&
    (!decide (i.2.1 < i.1.length) ||
      decide (c.2.length = i.2.1) && c.1.all fun t => decide (c.1.count t < c.2.length + 1))

/-- With unit lengths, the tasks running at time `u` are those that start at `u`. -/
private theorem running_eq {i : PrecedenceConstrainedSchedulingInstance} (h : ∀ l ∈ i.1, l = 1)
    (σ : Task i → ℕ) (u : ℕ) : running i σ u = Finset.univ.filter fun t => σ t = u := by
  ext t
  have ht : taskLength i t = 1 := h _ (List.get_mem _ _)
  simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, ht]
  omega

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible schedule. -/
private theorem check_sound {i : PrecedenceConstrainedSchedulingInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  obtain ⟨lens, m, L, D⟩ := i
  obtain ⟨s, pad⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hl, hm⟩, hp⟩, hc⟩, hD⟩, hn, hs⟩, hprec⟩, hcap⟩ := h
  simp only [pairOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at hp
  simp only [composeOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hlen (t : Fin lens.length) : taskLength (lens, m, L, D) t = 1 := hl _ (List.get_mem _ _)
  have hsD : ∀ x ∈ s, x < D := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    exact hs (lens[k], s[k]) (List.mem_iff_getElem.mpr ⟨k, by simp [hn, hk], by simp⟩)
  let σ : Task (lens, m, L, D) → ℕ := fun t => s.getD t 0
  have hof : List.ofFn σ = s := by
    refine List.ext_getElem (by simp [hn]) fun k h₁ h₂ => ?_
    simp [σ, List.getElem?_eq_getElem h₂]
  refine ⟨⟨hl, hm, fun p hp' => (hp p hp').1, ?_, hD⟩, σ, fun u => ?_, fun t => ?_, ?_⟩
  · exact { irrefl := fun a ha => (hp _ ha).2 rfl
            trans := fun a b c hab hbc => by
              obtain ⟨⟨r₁, r₂⟩, hr, h₁, h₂⟩ := (hc _ hab _ hbc).resolve_left (not_not.mpr rfl)
              dsimp only at h₁ h₂
              subst h₁ h₂
              exact hr }
  · rw [running_eq hl]
    by_cases hnm : lens.length ≤ m
    · exact (Finset.card_le_univ _).trans (by simpa using hnm)
    · obtain ⟨hpad, hcount⟩ := hcap.resolve_left (by omega)
      have hc' : (List.ofFn σ).count u ≤ m := by
        rw [hof]
        by_cases hu : u ∈ s
        · have := hcount u hu
          omega
        · rw [List.count_eq_zero_of_not_mem hu]
          exact Nat.zero_le _
      simpa using hc'
  · have ht : (t : ℕ) < s.length := hn ▸ t.2
    change s.getD t 0 + taskLength (lens, m, L, D) t ≤ D
    rw [hlen, List.getD_eq_getElem _ _ ht]
    exact hsD _ (List.getElem_mem ht)
  · intro t t' h
    rw [hlen]
    exact hprec _ h

/-- The certificate of a schedule `σ`: its start times, in task order, and `m` zeros when `m` is
below the number of tasks. -/
private def certificateOf (i : PrecedenceConstrainedSchedulingInstance) (σ : Task i → ℕ) :
    Certificate :=
  (List.ofFn σ, if i.2.1 < i.1.length then List.replicate i.2.1 0 else [])

/-- **Completeness.** A well-formed instance with a feasible schedule `σ` passes the certificate
of `σ`. -/
private theorem check_complete {i : PrecedenceConstrainedSchedulingInstance} (hw : WellFormed i)
    {σ : Task i → ℕ} (hcap : ∀ u, (running i σ u).card ≤ i.2.1)
    (hD : ∀ t, σ t + taskLength i t ≤ i.2.2.2)
    (hP : ∀ t t', Prec i t t' → σ t + taskLength i t ≤ σ t') :
    check i (certificateOf i σ) = true := by
  obtain ⟨lens, m, L, D⟩ := i
  obtain ⟨hl, hm, hpairs, hso, hD0⟩ := hw
  dsimp only at hcap hD hl hm hpairs hD0
  have hlen (t : Fin lens.length) : taskLength (lens, m, L, D) t = 1 := hl _ (List.get_mem _ _)
  simp only [check, certificateOf, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, List.all_eq_true, List.length_ofFn]
  refine ⟨⟨⟨⟨⟨⟨⟨hl, hm⟩, fun p hp => ?_⟩, fun p hp q hq => ?_⟩, hD0⟩, trivial, fun p hp => ?_⟩,
    fun p hp => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hpairs p hp
    simp only [pairOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    refine ⟨⟨h₁, h₂⟩, fun he => hso.irrefl ⟨p.1, h₁⟩ ?_⟩
    change (p.1, p.1) ∈ L
    rwa [show (p.1, p.1) = p from Prod.ext rfl he]
  · simp only [composeOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases he : p.2 = q.1
    · obtain ⟨hp₁, hp₂⟩ := hpairs p hp
      obtain ⟨-, hq₂⟩ := hpairs q hq
      have hpq : Prec (lens, m, L, D) ⟨p.1, hp₁⟩ ⟨q.2, hq₂⟩ := by
        refine hso.trans _ ⟨p.2, hp₂⟩ _ hp ?_
        change (p.2, q.2) ∈ L
        rwa [he]
      exact Or.inr ⟨(p.1, q.2), hpq, rfl, rfl⟩
    · exact Or.inl he
  · obtain ⟨-, h₂⟩ := List.of_mem_zip hp
    obtain ⟨t, ht⟩ := List.mem_ofFn.mp h₂
    have := hD t
    rw [hlen] at this
    omega
  · obtain ⟨h₁, h₂⟩ := hpairs p hp
    rw [List.getD_eq_getElem _ _ (by simpa using h₁), List.getD_eq_getElem _ _ (by simpa using h₂),
      List.getElem_ofFn, List.getElem_ofFn]
    have := hP ⟨p.1, h₁⟩ ⟨p.2, h₂⟩ hp
    rw [hlen] at this
    exact this
  · by_cases hmn : m < lens.length
    · refine Or.inr ⟨by simp [hmn], fun x _ => ?_⟩
      have := hcap x
      rw [running_eq hl] at this
      have h' : (List.ofFn σ).count x ≤ m := by simpa using this
      simp only [hmn, ite_true, List.length_replicate]
      omega
    · exact Or.inl hmn

/-! ### The certificate is short -/

-- Copy of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-- **The certificate is short.** The certificate of a schedule that meets the deadline is at
most `5 (|x| + 1)²` bits long on an encoding `x` of the instance. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : PrecedenceConstrainedSchedulingInstance} (hx : bitDecode x = some i) {σ : Task i → ℕ}
    (hD : ∀ t, σ t + taskLength i t ≤ i.2.2.2) :
    (bitEncode (certificateOf i σ)).length ≤ 5 * (x.length + 1) ^ 2 := by
  obtain ⟨lens, m, L, D⟩ := i
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Mp, r₂, rfl, -, hr₂⟩ := decoded_pair_parts hr₁
  obtain ⟨Lp, Dp, rfl, -, hDp⟩ := decoded_pair_parts hr₂
  have eD : decodeNat Dp = D := Option.some.inj hDp
  have hn : lens.length ≤ Np.length := decoded_list_length_le hNp
  have hsD : D.size ≤ Dp.length + 1 := eD ▸ size_decodeNat_le Dp
  have h₁ : (bitEncode (List.ofFn σ)).length ≤ lens.length * (2 * D.size + 1) := by
    have := list_nat_encode_length_le (List.ofFn σ) D.size fun a ha => by
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
      exact Nat.size_le_size ((Nat.le_add_right _ _).trans (hD t))
    simpa using this
  have h₂ : (bitEncode (α := List ℕ)
      (if m < lens.length then List.replicate m 0 else [])).length ≤ lens.length := by
    split_ifs with hm
    · have := list_nat_encode_length_le (List.replicate m 0) 0 fun a ha => by
        simp [List.eq_of_mem_replicate ha]
      simp only [List.length_replicate] at this
      omega
    · exact Nat.zero_le _
  change (delimit (bitEncode (List.ofFn σ)) ++ bitEncode (α := List ℕ)
    (if m < lens.length then List.replicate m 0 else [])).length ≤ _
  simp only [List.length_append, length_delimit]
  set X := 2 * Np.length + 1 + (2 * Mp.length + 1 + (2 * Lp.length + 1 + Dp.length))
  have h₃ : lens.length * (2 * D.size + 1) ≤ X * (2 * X + 3) := Nat.mul_le_mul (by omega) (by omega)
  have hnX : lens.length ≤ X := by omega
  have key : 2 * (X * (2 * X + 3)) + 1 + X ≤ 5 * (X + 1) ^ 2 := by nlinarith
  linarith

/-! ### The check on raw bit strings -/

/-- A length `l` equal to `1`, read on `delimit c ++ l` for any `c`. -/
private def lengthOkRaw (_ l : List Bool) : Bool := decide (decodeNat l = 1)

/-- A pair `p` that names two different tasks, read on `delimit N ++ p` for the raw list `N` of
lengths: both entries are below the number of frames of `N`, and they differ. -/
private def pairOkRaw (N p : List Bool) : Bool :=
  frameLt (firstFrame p) N && frameLt (afterFrame p) N &&
    !decide (decodeNat (firstFrame p) = decodeNat (afterFrame p))

/-- A pair `r` that composes the pairs `p` and `q`, read on `delimit (delimit p ++ q) ++ r`. -/
private def composedRaw (c r : List Bool) : Bool :=
  decide (decodeNat (firstFrame r) = decodeNat (firstFrame (firstFrame c))) &&
    decide (decodeNat (afterFrame r) = decodeNat (afterFrame (afterFrame c)))

/-- `composeOk` on raw pairs `p` and `q`, read on `delimit (delimit p ++ L) ++ q` for the raw list
`L` of pairs. -/
private def composeOkRaw (c q : List Bool) : Bool :=
  !decide (decodeNat (afterFrame (firstFrame c)) = decodeNat (firstFrame q)) ||
    anyF composedRaw (delimit (firstFrame c) ++ q) (afterFrame c)

/-- `composeOk` for a raw pair `p` and every pair of the raw list `L`, read on `delimit L ++ p`. -/
private def composeAllRaw (L p : List Bool) : Bool :=
  allF composeOkRaw (delimit p ++ L) L

/-- A start time `s` below the deadline, read on `delimit D ++ delimit l ++ s` (`l`, the length
of the task, is checked separately). -/
private def slotOkRaw (D _ s : List Bool) : Bool := decide (decodeNat s < decodeNat D)

/-- A pair `p = (a, b)` with `σ(a) < σ(b)`, read on `delimit S ++ p` for the raw start times `S`
(a missing start time reads as `0`). -/
private def precOkRaw (S p : List Bool) : Bool :=
  decide (decodeNat (frameAt (firstFrame p) S) < decodeNat (frameAt (afterFrame p) S))

-- Copy of the private `natStep`, `natFinish`, `scan_nat_aux` and `scan_nat` of
-- `KAnonymityMemNP.lean`: the scan that appends `true` to a payload that ends in `false`.
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF lengthOkRaw [] (firstFrame x) &&
    decide (decodeNat [] < decodeNat (firstFrame (afterFrame x))) &&
    allF pairOkRaw (firstFrame x) (firstFrame (afterFrame (afterFrame x))) &&
    allF composeAllRaw (firstFrame (afterFrame (afterFrame x)))
      (firstFrame (afterFrame (afterFrame x))) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame (afterFrame x)))) &&
    all2 slotOkRaw (afterFrame (afterFrame (afterFrame x))) (firstFrame x) (firstFrame w) &&
    allF precOkRaw (firstFrame w) (firstFrame (afterFrame (afterFrame x))) &&
    (!frameLt (firstFrame (afterFrame x)) (firstFrame x) ||
      frameCountEq (firstFrame (afterFrame x)) (afterFrame w) &&
        FrameCount.countCheck false (frameMap natStep natFinish none (firstFrame w))
          (true :: frameMarks (afterFrame w)))

-- Adapted from `ConjunctiveBooleanQueryMemNP.verify`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PrecedenceConstrainedSchedulingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

-- Copy of the private `decodeNat_eq_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem lengthOkRaw_eq (c : List Bool) {l : List Bool} {a : ℕ}
    (h : bitDecode l = some a) : lengthOkRaw c l = decide (a = 1) := by
  rw [lengthOkRaw, decodeNat_eq_of_decode h]

private theorem pairOkRaw_eq {N p : List Bool} {lens : List ℕ} {q : ℕ × ℕ}
    (hN : bitDecode N = some lens) (hp : bitDecode p = some q) :
    pairOkRaw N p = pairOk lens.length q := by
  obtain ⟨a, b⟩ := q
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  simp only [pairOkRaw, pairOk, frameLt_decode hN, decodeNat_eq_of_decode ha,
    decodeNat_eq_of_decode hb]

private theorem composedRaw_eq {p q r : List Bool} {a b e : ℕ × ℕ} (hp : bitDecode p = some a)
    (hq : bitDecode q = some b) (hr : bitDecode r = some e) :
    composedRaw (delimit p ++ q) r = (decide (e.1 = a.1) && decide (e.2 = b.2)) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨ha₁, -⟩ := decode_pair_fields hp
  obtain ⟨-, hb₂⟩ := decode_pair_fields hq
  obtain ⟨he₁, he₂⟩ := decode_pair_fields hr
  simp only [composedRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_eq_of_decode ha₁,
    decodeNat_eq_of_decode hb₂, decodeNat_eq_of_decode he₁, decodeNat_eq_of_decode he₂]

private theorem composeOkRaw_eq {Lr p q : List Bool} {L : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (hL : bitDecode Lr = some L) (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    composeOkRaw (delimit p ++ Lr) q = composeOk L a b := by
  rw [composeOkRaw, firstFrame_delimit, afterFrame_delimit,
    anyF_decode hL (fun r e hr => composedRaw_eq hp hq hr)]
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨-, ha₂⟩ := decode_pair_fields hp
  obtain ⟨hb₁, -⟩ := decode_pair_fields hq
  simp only [composeOk, decodeNat_eq_of_decode ha₂, decodeNat_eq_of_decode hb₁]

private theorem composeAllRaw_eq {Lr p : List Bool} {L : List (ℕ × ℕ)} {a : ℕ × ℕ}
    (hL : bitDecode Lr = some L) (hp : bitDecode p = some a) :
    composeAllRaw Lr p = L.all (composeOk L a) := by
  rw [composeAllRaw, allF_decode hL (fun q b hq => composeOkRaw_eq hL hp hq)]

private theorem slotOkRaw_eq (D l : List Bool) {s : List Bool} {t : ℕ}
    (hs : bitDecode s = some t) : slotOkRaw D l s = decide (t < decodeNat D) := by
  rw [slotOkRaw, decodeNat_eq_of_decode hs]

/-- The start time at a binary index of the raw start times, `0` past their end. -/
private theorem decodeNat_frameAt {S : List Bool} {s : List ℕ} (hS : bitDecode S = some s)
    (j : List Bool) : decodeNat (frameAt j S) = s.getD (decodeNat j) 0 := by
  rw [decode_list_nat] at hS
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hS
  simp only [frameAt, hb]
  exact (List.getD_map bs [] decodeNat).symm

private theorem precOkRaw_eq {S p : List Bool} {s : List ℕ} {q : ℕ × ℕ}
    (hS : bitDecode S = some s) (hp : bitDecode p = some q) :
    precOkRaw S p = decide (s.getD q.1 0 < s.getD q.2 0) := by
  obtain ⟨a, b⟩ := q
  obtain ⟨ha, hb⟩ := decode_pair_fields hp
  simp only [precOkRaw, decodeNat_frameAt hS, decodeNat_eq_of_decode ha,
    decodeNat_eq_of_decode hb]

/-- The multiplicity check on the normalized raw start times compares the multiplicity of each
start time with the length of `u`. -/
private theorem countCheck_eq {S : List Bool} {s : List ℕ} (hS : bitDecode S = some s)
    (u : List Bool) :
    FrameCount.countCheck false (frameMap natStep natFinish none S) u =
      s.all fun t => decide (s.count t < u.length) := by
  rw [decode_list_nat] at hS
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hS
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [blocks_decode_sound hb, frameMap_frames]
  simp only [scan_nat, normalizeNat_eq_encode_decode]
  rw [show (bs.map fun p => delimit (encodeNat (decodeNat p))) =
      ((bs.map decodeNat).map encodeNat).map delimit by simp [Function.comp_def]]
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.all_map]
  congr 1
  funext t
  have hc : (bs.map (encodeNat ∘ decodeNat)).count (encodeNat (decodeNat t)) =
      (bs.map decodeNat).count (decodeNat t) := by
    rw [← List.map_map]
    exact List.count_map_of_injective _ _ hinj _
  simp only [Function.comp_apply, List.map_map, hc]
  by_cases h : u.length ≤ (bs.map decodeNat).count (decodeNat t)
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

private theorem length_frameMarks {P : List Bool} {pad : List ℕ} (hP : bitDecode P = some pad) :
    (frameMarks P).length = pad.length := by
  rw [decode_list_nat] at hP
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hP
  rw [blocks_decode_sound hb, frameMarks_frames, List.length_replicate, List.length_map]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : PrecedenceConstrainedSchedulingInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨lens, m, L, D⟩ := i
  obtain ⟨s, pad⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hM, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hL, hD⟩ := decode_pair_fields hx₂
  obtain ⟨hS, hP⟩ := decode_pair_fields hw
  simp only [checkRaw, check]
  rw [allF_decode hN (fun l a hl => lengthOkRaw_eq [] hl),
    allF_decode hL (fun p q hp => pairOkRaw_eq hN hp),
    allF_decode hL (fun p q hp => composeAllRaw_eq hL hp),
    all2_decode hN hS (fun l t a b _ ht => slotOkRaw_eq (afterFrame (afterFrame (afterFrame x)))
      l ht),
    allF_decode hL (fun p q hp => precOkRaw_eq hS hp),
    frameLt_decode hN, frameCountEq_decode hP, countCheck_eq hS, List.length_cons,
    length_frameMarks hP, decodeNat_eq_of_decode hM, decodeNat_eq_of_decode hD]
  rfl

-- Adapted from `ConjunctiveBooleanQueryMemNP.verify_of_decode`.
private theorem verify_of_decode {x w : List Bool} {i : PrecedenceConstrainedSchedulingInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

-- Adapted from `ConjunctiveBooleanQueryMemNP.verify_of_decode_none_left`.
private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := PrecedenceConstrainedSchedulingInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

-- Adapted from `ConjunctiveBooleanQueryMemNP.verify_of_decode_none_right`.
private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLen : IsPolyTime fun s => lengthOkRaw (firstFrame s) (afterFrame s) :=
    polyNatEq hA (polyConst [true])
  have hPair : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (hA.comp hF) hF)
      (polyFrameLt (hA.comp hA) hF)) (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA)))
  have hComposed : IsPolyTime fun s => composedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) ((hF.comp hF).comp hF))
      (polyNatEq (hA.comp hA) ((hF.comp hA).comp hA))
  have hComposeOk : IsPolyTime fun s => composeOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ((hF.comp hF).comp hA) (hA.comp hF)))
      (polyAnyF hComposed (polyPack (hF.comp hF) hA) (hF.comp hA))
  have hComposeAll : IsPolyTime fun s => composeAllRaw (firstFrame s) (afterFrame s) :=
    polyAllF hComposeOk (polyPack hA hF) hF
  have hSlot : IsPolyTime fun s => slotOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hA) hF
  have hPrec : IsPolyTime fun s => precOkRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (polyFrameAt (hA.comp hF) hF) (polyFrameAt (hA.comp hA) hF)
  have hMarks : IsPolyTime frameMarks := polyScan _ _ _
  have hN := hX.comp hF
  have hM := (hX.comp hA).comp hF
  have hL := ((hX.comp hA).comp hA).comp hF
  have hD := ((hX.comp hA).comp hA).comp hA
  have hS := hW.comp hF
  have hP := hW.comp hA
  have hCount : IsPolyTime fun s => FrameCount.countCheck false
      (frameMap natStep natFinish none (firstFrame (W s)))
      (true :: frameMarks (afterFrame (W s))) :=
    (polyPair (hS.comp (polyFrameMap natStep natFinish none))
      (polyAppend (polyConst [true]) (hP.comp hMarks))).comp
      (FrameCount.isPolyTime_countCheck false)
  have hCap := combine Bool.or (polyNotB (polyFrameLt hM hN))
    (combine Bool.and (polyFrameCountEq hM hP) hCount)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (polyAllF hLen (polyConst []) hN)
      (polyNatLt (polyConst []) hM)) (polyAllF hPair hN hL)) (polyAllF hComposeAll hL hL))
      (polyNatLt (polyConst []) hD)) (polyAll2 hSlot hD hN hS)) (polyAllF hPrec hS hL)) hCap

-- Adapted from `ConjunctiveBooleanQueryMemNP.polyVerify`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable PrecedenceConstrainedSchedulingInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod (polyDecodable_list (polyDecodable_prod
        polyDecodable_nat polyDecodable_nat)) polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

-- Adapted from `ConjunctiveBooleanQueryMemNP.conjunctiveBooleanQuery_mem_NP`.
/-- **PRECEDENCE CONSTRAINED SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem precedenceConstrainedScheduling_mem_NP :
    precedenceConstrainedSchedulingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 5 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PrecedenceConstrainedSchedulingInstance) x with
  | none =>
    simp [precedenceConstrainedSchedulingDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [precedenceConstrainedSchedulingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hcap, hD, hP⟩
      refine ⟨bitEncode (certificateOf i σ), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hD
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hcap hD hP
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
