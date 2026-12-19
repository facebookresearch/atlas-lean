/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AcyclicPartitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.PartitionReductions
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Combinatorics.Digraph.FiniteDAG
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# ACYCLIC PARTITION belongs to NP

A certificate for a well-formed ACYCLIC PARTITION instance `(n, ws, arcs, B, K)` is a list `cs` of
`n` natural numbers assigning a block label `cs[v]` to each vertex `v < n` in topological order of
the quotient digraph: every arc `(u, v, c)` satisfies `cs[u] ≤ cs[v]`.

* Since the quotient digraph of a feasible partition on `{0, ..., n - 1}` is finite and acyclic, it
  admits an injective topological ordering into `{0, ..., n - 1}`
  (`Digraph.IsAcyclic.exists_isTopologicalOrder`), giving a certificate `cs` of length `n` with
  every entry below `n` (`check_complete`). Because `WellFormed` requires `ws.length = n`, the raw
  input length bounds `n`, so `bitEncode cs` has length at most `x.length * (2 * x.length + 1)`.
* Conversely, if `cs[u] ≤ cs[v]` for every arc `(u, v, c)`, then every `quotientArc` strictly
  increases the block label, so `Relation.TransGen (quotientArc i p)` is irreflexive
  (`check_sound`).
* The raw verifier `verify` checks decodability via `FrameLoop.PolyDecodable`, checks framing,
  positivity, arc validity, acyclicity, duplicate-freeness of arcs, block weight sums against `B`,
  and cut arc cost sum against `K` using `FrameLoop`, bounded iteration (`IsPolyTime.iterate`), and
  the binary list-summation map from `Partition.reduceToSubsetSum` (`polyVerify`).

Source: derived here, for ACYCLIC PARTITION, problem [ND15] of M. R. Garey and D. S. Johnson,
*Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979)
(not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AcyclicPartition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: a list of `n` block labels, in topological order of the quotient digraph. -/
private abbrev Certificate := List ℕ

/-- An arc `(u, v, c)` has distinct endpoints below `n` and positive cost. -/
private def arcWellFormed (n : ℕ) (a : ℕ × ℕ × ℕ) : Bool :=
  decide (a.1 < n) && decide (a.2.1 < n) && !decide (a.1 = a.2.1) && decide (0 < a.2.2)

/-- No two arcs share the same ordered pair of endpoints. -/
private def arcsNodup : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | a :: rest =>
      !rest.any (fun b => decide (a.1 = b.1) && decide (a.2.1 = b.2.1)) && arcsNodup rest

/-- An arc does not go backward in the block ordering `cs`. -/
private def arcAcyclic (cs : Certificate) (a : ℕ × ℕ × ℕ) : Bool :=
  !decide (cs.getD a.2.1 0 < cs.getD a.1 0)

/-- Total weight of the vertices assigned to block `b`. -/
private def blockWeightSum (b : ℕ) (cs ws : List ℕ) : ℕ :=
  (((cs.zip ws).filter fun p => decide (p.1 = b)).map Prod.snd).sum

/-- Total cost of the arcs whose endpoints lie in different blocks. -/
private def cutCostSum (cs : Certificate) (arcs : List (ℕ × ℕ × ℕ)) : ℕ :=
  ((arcs.filter fun a => decide (cs.getD a.1 0 ≠ cs.getD a.2.1 0)).map fun a => a.2.2).sum

/-- The check of a certificate against a decoded instance. -/
private def check (i : AcyclicPartitionInstance) (cs : Certificate) : Bool :=
  let (n, ws, arcs, B, K) := i
  decide (ws.length = n) &&
    ws.all (fun w => decide (0 < w)) &&
    arcsNodup arcs &&
    arcs.all (arcWellFormed n) &&
    decide (0 < B) &&
    decide (0 < K) &&
    decide (cs.length = n) &&
    arcs.all (arcAcyclic cs) &&
    cs.all (fun b => !decide (B < blockWeightSum b cs ws)) &&
    !decide (K < cutCostSum cs arcs)

private theorem arcsNodup_iff (arcs : List (ℕ × ℕ × ℕ)) :
    arcsNodup arcs = true ↔ (arcs.map fun a => (a.1, a.2.1)).Nodup := by
  induction arcs with
  | nil => simp [arcsNodup]
  | cons a rest ih =>
    rw [arcsNodup, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, ih, List.map_cons,
      List.nodup_cons]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hmem => ?_, h2⟩
      obtain ⟨b, hb, heq⟩ := List.mem_map.mp hmem
      have hpair := Prod.mk.inj heq
      have := h1 b hb
      simp [hpair.1, hpair.2] at this
    · rintro ⟨h1, h2⟩
      refine ⟨fun b hb => ?_, h2⟩
      intro heq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
      exact h1 (List.mem_map.mpr ⟨b, hb, Prod.ext heq.1.symm heq.2.symm⟩)

private theorem blockWeightSum_eq_finset_sum (b : ℕ) (cs ws : List ℕ)
    (hlen : cs.length = ws.length) :
    blockWeightSum b cs ws =
      ∑ v ∈ (Finset.range cs.length).filter (fun v => cs.getD v 0 = b), ws.getD v 0 := by
  rw [Finset.sum_filter]
  induction cs generalizing ws with
  | nil =>
    cases ws with
    | nil => simp [blockWeightSum]
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      rw [← ih ws hlen]
      simp only [blockWeightSum, List.zip_cons_cons, List.filter_cons]
      by_cases hcb : c = b <;> simp [hcb, add_comm]

/-- **Soundness.** A passing certificate witnesses a well-formed, feasible instance. -/
private theorem check_sound {i : AcyclicPartitionInstance} {cs : Certificate}
    (h : check i cs = true) : WellFormed i ∧ AcyclicPartitionFeasible i := by
  obtain ⟨n, ws, arcs, B, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hwlen, hwpos⟩, hnodup⟩, harcs⟩, hB⟩, hK⟩, hcslen⟩, hacyc⟩, hblk⟩, hcut⟩ := h
  have hwf : WellFormed (n, ws, arcs, B, K) := by
    refine ⟨hwlen, hwpos, (arcsNodup_iff arcs).mp hnodup, fun a ha => ?_, hB, hK⟩
    have ha' := harcs a ha
    simp only [arcWellFormed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at ha'
    exact ⟨ha'.1.1.1, ha'.1.1.2, ha'.1.2, ha'.2⟩
  refine ⟨hwf, fun v => cs.getD v 0, ?_, ?_, ?_⟩
  · have hlt : ∀ b₁ b₂,
        quotientArc (n, ws, arcs, B, K) (fun v => cs.getD v 0) b₁ b₂ → b₁ < b₂ := by
      rintro b₁ b₂ ⟨hne, a, ha, rfl, rfl⟩
      have ha' := hacyc a ha
      simp only [arcAcyclic, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at ha'
      dsimp only at hne ⊢
      omega
    have htrans : ∀ b₁ b₂,
        Relation.TransGen (quotientArc (n, ws, arcs, B, K) (fun v => cs.getD v 0)) b₁ b₂ →
          b₁ < b₂ := by
      intro b₁ b₂ hpath
      induction hpath with
      | single hstep => exact hlt _ _ hstep
      | tail _ hstep ih => exact lt_trans ih (hlt _ _ hstep)
    intro b hcyc
    exact lt_irrefl b (htrans b b hcyc)
  · intro b
    by_cases hb : b ∈ cs
    · have hle := hblk b hb
      rw [blockWeightSum_eq_finset_sum b cs ws (hcslen.trans hwlen.symm), hcslen] at hle
      exact hle
    · have hempty : (Finset.range n).filter (fun v => cs.getD v 0 = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv
        simp only [Finset.mem_range] at hv
        have hv' : v < cs.length := hcslen.symm ▸ hv
        rw [List.getD_eq_getElem _ _ hv']
        intro heq
        exact hb (heq ▸ List.getElem_mem hv')
      rw [hempty, Finset.sum_empty]
      exact Nat.zero_le _
  · exact hcut

/-- **Completeness.** Every well-formed, feasible instance has a certificate of length `n` with all
entries below `n` that passes `check`. -/
private theorem check_complete {i : AcyclicPartitionInstance} (hw : WellFormed i)
    (hf : AcyclicPartitionFeasible i) :
    ∃ cs : Certificate, cs.length = i.1 ∧ (∀ c ∈ cs, c < i.1) ∧ check i cs = true := by
  classical
  obtain ⟨n, ws, arcs, B, K⟩ := i
  obtain ⟨hwlen, hwpos, hnodup, harcs, hB, hK⟩ := hw
  obtain ⟨p, hacyc, hwt, hcut⟩ := hf
  let S : Finset ℕ := (Finset.range n).image p
  have hScard : S.card ≤ n := (Finset.card_image_le).trans (by simp)
  have hmemS : ∀ v < n, p v ∈ S := fun v hv =>
    Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hv, rfl⟩
  let G : Digraph {b // b ∈ S} :=
    { Adj := fun u v => quotientArc (n, ws, arcs, B, K) p u.val v.val }
  have hGacyc : G.IsAcyclic := by
    intro u hpath
    exact hacyc u.val (Relation.TransGen.lift Subtype.val (fun _ _ h => h) u u hpath)
  obtain ⟨σ, hσ⟩ := hGacyc.exists_isTopologicalOrder
  let cs : Certificate := List.ofFn fun v : Fin n => (σ ⟨p v.val, hmemS v.val v.isLt⟩).val
  have hcslen : cs.length = n := List.length_ofFn
  have hgetD : ∀ (v : ℕ) (hv : v < n), cs.getD v 0 = (σ ⟨p v, hmemS v hv⟩).val := by
    intro v hv
    rw [List.getD_eq_getElem _ _ (by omega)]
    simp [cs]
  have hσinj : ∀ (u v : ℕ) (hu : u < n) (hv : v < n),
      (σ ⟨p u, hmemS u hu⟩).val = (σ ⟨p v, hmemS v hv⟩).val → p u = p v := by
    intro u v hu hv heq
    exact congrArg Subtype.val (σ.injective (Fin.ext heq))
  refine ⟨cs, hcslen, ?_, ?_⟩
  · intro c hc
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hc
    exact ((σ ⟨p v.val, hmemS v.val v.isLt⟩).isLt.trans_eq (Fintype.card_coe S)).trans_le hScard
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hwlen, hwpos⟩, (arcsNodup_iff arcs).mpr hnodup⟩, fun a ha => ?_⟩, hB⟩, hK⟩,
      hcslen⟩, fun a ha => ?_⟩, fun b hb => ?_⟩, ?_⟩
    · obtain ⟨hu, hv, hne, hc⟩ := harcs a ha
      simp [arcWellFormed, hu, hv, hne, hc]
    · obtain ⟨hu, hv, -, -⟩ := harcs a ha
      simp only [arcAcyclic, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      rw [hgetD a.1 hu, hgetD a.2.1 hv]
      by_cases heq : p a.1 = p a.2.1
      · have hsub : (⟨p a.1, hmemS a.1 hu⟩ : {b // b ∈ S}) = ⟨p a.2.1, hmemS a.2.1 hv⟩ :=
          Subtype.ext heq
        rw [hsub]
      · exact (Fin.lt_def.mp (hσ ⟨heq, a, ha, rfl, rfl⟩)).le
    · obtain ⟨v₀, rfl⟩ := List.mem_ofFn.mp hb
      rw [blockWeightSum_eq_finset_sum _ cs ws (hcslen.trans hwlen.symm), hcslen]
      have hfilt : (Finset.range n).filter
            (fun v => cs.getD v 0 = (σ ⟨p v₀.val, hmemS v₀.val v₀.isLt⟩).val) =
          (Finset.range n).filter (fun v => p v = p v₀.val) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hv, heq⟩
          rw [hgetD v hv] at heq
          exact ⟨hv, hσinj v v₀.val hv v₀.isLt heq⟩
        · rintro ⟨hv, heq⟩
          rw [hgetD v hv]
          exact ⟨hv, congrArg (fun x => (σ x).val) (Subtype.ext heq)⟩
      rw [hfilt]
      exact hwt (p v₀.val)
    · have hfilt : arcs.filter (fun a => decide (cs.getD a.1 0 ≠ cs.getD a.2.1 0)) =
          arcs.filter (fun a => decide (p a.1 ≠ p a.2.1)) := by
        apply List.filter_congr
        intro a ha
        obtain ⟨hu, hv, -, -⟩ := harcs a ha
        rw [hgetD a.1 hu, hgetD a.2.1 hv]
        simp only [decide_eq_decide]
        constructor
        · intro hne heq
          exact hne (congrArg (fun x => (σ x).val) (Subtype.ext heq))
        · intro hne heq
          exact hne (hσinj a.1 a.2.1 hu hv heq)
      simpa only [cutCostSum, hfilt] using hcut

/-! ### Raw binary summation and iterative loops -/

/-- The sum of a raw framed list of binary naturals, read from `Partition.reduceToSubsetSum`. -/
private def sumListRaw (y : List Bool) : List Bool :=
  firstFrame (Partition.reduceToSubsetSum y)

private theorem polySumListRaw : IsPolyTime sumListRaw :=
  Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame

private theorem decodeNat_sumListRaw_frames (ps : List (List Bool)) :
    decodeNat (sumListRaw (ps.map delimit).flatten) = (ps.map decodeNat).sum := by
  have h : bitDecode (α := List ℕ) (ps.map delimit).flatten = some (ps.map decodeNat) := by
    rw [decode_list_nat, undelimitBlocks_flatten_delimit]
    rfl
  simp only [sumListRaw, Partition.reduceToSubsetSum, h, Cslib.Complexity.Karp.encodeSS,
    firstFrame_delimit, decode_encodeNat]

/-! #### Raw duplicate check on arcs -/

/-- Two raw arc payloads `(u, v, c)` share the same `(u, v)` endpoints. -/
private def sameEndpointsRaw (a b : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) &&
    decide (decodeNat (firstFrame (afterFrame a)) = decodeNat (firstFrame (afterFrame b)))

private theorem polySameEndpointsRaw :
    IsPolyTime fun s => sameEndpointsRaw (firstFrame s) (afterFrame s) :=
  combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame))

private def stNodup (ok : Bool) (rest : List Bool) : List Bool :=
  delimit [ok] ++ rest

private def stepNodup (s : List Bool) : List Bool :=
  let ok := (firstFrame s).headD false
  let rest := afterFrame s
  stNodup (ok && (rest.isEmpty ||
    ((undelimit rest).isSome && !anyF sameEndpointsRaw (firstFrame rest) (afterFrame rest))))
    (afterFrame rest)

private theorem length_stepNodup (s : List Bool) : (stepNodup s).length ≤ s.length + 3 := by
  have h₁ := length_frames s
  have h₂ := length_afterFrame_le (afterFrame s)
  simp only [stepNodup, stNodup, List.length_append, length_delimit, List.length_cons,
    List.length_nil]
  omega

private theorem polyStepNodup : IsPolyTime stepNodup := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hok := combine Bool.and (polyHead hF) (combine Bool.or (hA.comp polyIsEmpty)
    (combine Bool.and (hA.comp polyUndelimitIsSome)
      (polyNotB (polyAnyF polySameEndpointsRaw (hA.comp hF) (hA.comp hA)))))
  exact polyPack (hok.comp isPolyTime_singleton) (hA.comp hA)

private def arcsNodupRaw (xs : List Bool) : Bool :=
  let init := stNodup true xs
  (firstFrame (stepNodup^[(bitEncode init).length + 1] init)).headD false

private theorem polyArcsNodupRaw : IsPolyTime arcsNodupRaw := by
  have hinit : IsPolyTime (fun xs => stNodup true xs) :=
    polyPack (polyConst [true]) ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hiter := IsPolyTime.iterate polyStepNodup 9 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepNodup t
    omega)
  exact (hinit.comp hiter).comp (polyHead polyFirstFrame)

private theorem sameEndpointsRaw_eq {p q : List Bool} {a b : ℕ × ℕ × ℕ}
    (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
    sameEndpointsRaw p q = (decide (a.1 = b.1) && decide (a.2.1 = b.2.1)) := by
  obtain ⟨hu₁, hr₁⟩ := decode_pair_fields hp
  obtain ⟨hv₁, -⟩ := decode_pair_fields hr₁
  obtain ⟨hu₂, hr₂⟩ := decode_pair_fields hq
  obtain ⟨hv₂, -⟩ := decode_pair_fields hr₂
  simp only [sameEndpointsRaw, Option.some.inj hu₁, Option.some.inj hv₁,
    Option.some.inj hu₂, Option.some.inj hv₂]

private theorem stepNodup_iterate :
    ∀ (k : ℕ) (bs : List (List Bool)) (arcs : List (ℕ × ℕ × ℕ)) (ok : Bool),
      List.Forall₂ (fun b a => bitDecode b = some a) bs arcs → bs.length ≤ k →
      stepNodup^[k] (stNodup ok (bs.map delimit).flatten) =
        stNodup (ok && arcsNodup arcs) [] := by
  intro k
  induction k with
  | zero =>
    intro bs arcs ok hf hlen
    cases hf with
    | nil => simp [arcsNodup]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro bs arcs ok hf hlen
    rw [Function.iterate_succ_apply]
    cases hf with
    | nil =>
      have hfix : stepNodup (stNodup ok []) = stNodup ok [] := by
        unfold stepNodup stNodup
        rw [firstFrame_delimit, afterFrame_delimit]
        simp
      rw [List.map_nil, List.flatten_nil, hfix]
      simpa [arcsNodup] using ih [] [] ok List.Forall₂.nil (Nat.zero_le _)
    | @cons p a bs' rest hp hf' =>
      have hdec : bitDecode (α := List (ℕ × ℕ × ℕ)) (bs'.map delimit).flatten = some rest := by
        change (undelimitBlocks _).bind (List.mapM bitDecode) = some rest
        rw [undelimitBlocks_flatten_delimit, Option.bind_some]
        exact List.mapM_eq_some_iff_forall₂.mpr hf'
      have hany : anyF sameEndpointsRaw p (bs'.map delimit).flatten =
          rest.any (fun b => decide (a.1 = b.1) && decide (a.2.1 = b.2.1)) :=
        anyF_decode hdec (fun q b hq => sameEndpointsRaw_eq hp hq)
      have hne : (delimit p ++ (bs'.map delimit).flatten).isEmpty = false := by
        cases p <;> simp [delimit]
      have hstep : stepNodup (stNodup ok ((p :: bs').map delimit).flatten) =
          stNodup (ok && !rest.any (fun b => decide (a.1 = b.1) && decide (a.2.1 = b.2.1)))
            (bs'.map delimit).flatten := by
        simp only [stepNodup, stNodup, List.map_cons, List.flatten_cons, firstFrame_delimit,
          afterFrame_delimit, List.headD_cons, hne, undelimit_delimit,
          Option.isSome_some, Bool.false_or, Bool.true_and, hany]
      rw [hstep, ih bs' rest _ hf' (by simp at hlen; omega)]
      simp [arcsNodup, Bool.and_assoc]

private theorem arcsNodupRaw_eq {xs : List Bool} {arcs : List (ℕ × ℕ × ℕ)}
    (h : bitDecode (α := List (ℕ × ℕ × ℕ)) xs = some arcs) :
    arcsNodupRaw xs = arcsNodup arcs := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some arcs at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have hxs := blocks_decode_sound hb
  have hlen : bs.length ≤ (bitEncode (stNodup true xs)).length + 1 := by
    have hbl := blocks_length_le hb
    rw [length_bitEncode_bits]
    simp only [stNodup, List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega
  unfold arcsNodupRaw
  dsimp only
  rw [hxs]
  rw [stepNodup_iterate _ bs arcs true hf (by rw [← hxs]; exact hlen)]
  unfold stNodup
  rw [firstFrame_delimit]
  simp

/-! #### Raw selection of weights for one block -/

private def stSelW (b cs ws acc : List Bool) : List Bool :=
  delimit b ++ (delimit cs ++ (delimit ws ++ acc))

private def stepSelW (s : List Bool) : List Bool :=
  let b := firstFrame s
  let s₁ := afterFrame s
  let cs := firstFrame s₁
  let s₂ := afterFrame s₁
  let ws := firstFrame s₂
  let acc := afterFrame s₂
  if cs.isEmpty || ws.isEmpty then
    stSelW b [] [] acc
  else
    let c := firstFrame cs
    let w := firstFrame ws
    let acc' := if decide (decodeNat c = decodeNat b) then delimit w ++ acc else acc
    stSelW b (afterFrame cs) (afterFrame ws) acc'

private theorem length_stepSelW (s : List Bool) : (stepSelW s).length ≤ s.length + 4 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  have h₄ := length_afterFrame_le (firstFrame (afterFrame s))
  have h₅ := length_frames (firstFrame (afterFrame (afterFrame s)))
  simp only [stepSelW]
  split
  · simp only [stSelW, List.length_append, length_delimit, List.length_nil]
    omega
  · split <;> simp only [stSelW, List.length_append, length_delimit] <;> omega

private theorem polyStepSelW : IsPolyTime stepSelW := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hb := hF
  have hs₁ := hA
  have hcs := hs₁.comp hF
  have hs₂ := hs₁.comp hA
  have hws := hs₂.comp hF
  have hacc := hs₂.comp hA
  have hcond := combine Bool.or (hcs.comp polyIsEmpty) (hws.comp polyIsEmpty)
  have hdone := polyPack hb (polyPack (polyConst []) (polyPack (polyConst []) hacc))
  have hacc' := polyIte (polyNatEq (hcs.comp hF) hb)
    (polyPack (hws.comp hF) hacc) hacc
  have hcont := polyPack hb (polyPack (hcs.comp hA) (polyPack (hws.comp hA) hacc'))
  exact polyIte hcond hdone hcont

private def selectWeightsRaw (b cs ws : List Bool) : List Bool :=
  let init := stSelW b cs ws []
  afterFrame (afterFrame (afterFrame (stepSelW^[(bitEncode init).length + 1] init)))

private theorem polySelectWeightsRaw {b cs ws : List Bool → List Bool}
    (hb : IsPolyTime b) (hcs : IsPolyTime cs) (hws : IsPolyTime ws) :
    IsPolyTime fun s => selectWeightsRaw (b s) (cs s) (ws s) := by
  have hinit : IsPolyTime fun s => stSelW (b s) (cs s) (ws s) [] :=
    polyPack hb (polyPack hcs (polyPack hws (polyConst [])))
  have hiter := IsPolyTime.iterate polyStepSelW 12 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepSelW t
    omega)
  exact (hinit.comp hiter).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)

private def selWList (b : ℕ) :
    List (List Bool) → List (List Bool) → List (List Bool) → List (List Bool)
  | [], _, acc => acc
  | _, [], acc => acc
  | c :: cs, w :: ws, acc => selWList b cs ws (if decodeNat c = b then w :: acc else acc)

private theorem selWList_sum (b : ℕ) (cs ws acc : List (List Bool)) :
    ((selWList b cs ws acc).map decodeNat).sum =
      blockWeightSum b (cs.map decodeNat) (ws.map decodeNat) + (acc.map decodeNat).sum := by
  induction cs generalizing ws acc with
  | nil => simp [selWList, blockWeightSum]
  | cons c cs ih =>
    cases ws with
    | nil => simp [selWList, blockWeightSum]
    | cons w ws =>
      simp only [selWList, ih, blockWeightSum, List.map_cons, List.zip_cons_cons, List.filter_cons]
      by_cases hcb : decodeNat c = b
      · simp [hcb]
        omega
      · simp [hcb]

private theorem stepSelW_iterate (b : List Bool) :
    ∀ (k : ℕ) (cb wb ab : List (List Bool)), min cb.length wb.length + 1 ≤ k →
      stepSelW^[k] (stSelW b (cb.map delimit).flatten (wb.map delimit).flatten
          (ab.map delimit).flatten) =
        stSelW b [] [] ((selWList (decodeNat b) cb wb ab).map delimit).flatten := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro cb wb ab h
    have hfix (acc : List Bool) : stepSelW (stSelW b [] [] acc) = stSelW b [] [] acc := by
      simp [stepSelW, stSelW]
    rw [Function.iterate_succ_apply]
    cases cb with
    | nil =>
      have hs : stepSelW (stSelW b [] (wb.map delimit).flatten (ab.map delimit).flatten) =
          stSelW b [] [] (ab.map delimit).flatten := by
        simp [stepSelW, stSelW]
      simpa [selWList, hs] using Function.iterate_fixed (hfix (ab.map delimit).flatten) k
    | cons c cb =>
      cases wb with
      | nil =>
        have hs : stepSelW (stSelW b ((c :: cb).map delimit).flatten []
            (ab.map delimit).flatten) = stSelW b [] [] (ab.map delimit).flatten := by
          simp [stepSelW, stSelW]
        rw [List.map_nil, List.flatten_nil, hs]
        exact Function.iterate_fixed (hfix (ab.map delimit).flatten) k
      | cons w wb =>
        have hnc : (delimit c ++ (cb.map delimit).flatten).isEmpty = false := by
          cases c <;> simp [delimit]
        have hnw : (delimit w ++ (wb.map delimit).flatten).isEmpty = false := by
          cases w <;> simp [delimit]
        have hs : stepSelW (stSelW b ((c :: cb).map delimit).flatten ((w :: wb).map delimit).flatten
            (ab.map delimit).flatten) =
            stSelW b (cb.map delimit).flatten (wb.map delimit).flatten
              (((if decodeNat c = decodeNat b then w :: ab else ab).map delimit).flatten) := by
          simp only [stepSelW, stSelW, List.map_cons, List.flatten_cons, firstFrame_delimit,
            afterFrame_delimit, hnc, hnw, Bool.false_or, Bool.false_eq_true, ite_false]
          by_cases hcb : decodeNat c = decodeNat b <;> simp [hcb]
        rw [hs, ih cb wb _ (by simp at h; omega)]
        rfl

private theorem decodeNat_sum_selectWeightsRaw {b cs ws : List Bool} {csL wsL : List ℕ}
    (hcs : bitDecode (α := List ℕ) cs = some csL) (hws : bitDecode (α := List ℕ) ws = some wsL) :
    decodeNat (sumListRaw (selectWeightsRaw b cs ws)) = blockWeightSum (decodeNat b) csL wsL := by
  rw [decode_list_nat] at hcs hws
  obtain ⟨cb, hcb, rfl⟩ := Option.map_eq_some_iff.mp hcs
  obtain ⟨wb, hwb, rfl⟩ := Option.map_eq_some_iff.mp hws
  have ecs := blocks_decode_sound hcb
  have ews := blocks_decode_sound hwb
  have hlen : min cb.length wb.length + 1 ≤ (bitEncode (stSelW b cs ws [])).length + 1 := by
    have h1 := blocks_length_le hcb
    rw [length_bitEncode_bits]
    simp only [stSelW, List.length_append, length_delimit, List.length_nil]
    omega
  unfold selectWeightsRaw
  dsimp only
  have hnil : ([] : List Bool) = (([] : List (List Bool)).map delimit).flatten := rfl
  rw [ecs, ews]
  conv_lhs => rw [hnil]
  rw [stepSelW_iterate b _ cb wb [] (by rw [← ecs, ← ews, ← hnil]; exact hlen)]
  simp only [stSelW, afterFrame_delimit, decodeNat_sumListRaw_frames, selWList_sum, List.map_nil,
    List.sum_nil, Nat.add_zero]

/-! #### Raw selection of cut arc costs -/

private def stSelC (cs arcs acc : List Bool) : List Bool :=
  delimit cs ++ (delimit arcs ++ acc)

private def stepSelC (s : List Bool) : List Bool :=
  let cs := firstFrame s
  let s₁ := afterFrame s
  let arcs := firstFrame s₁
  let acc := afterFrame s₁
  if arcs.isEmpty then
    stSelC cs [] acc
  else
    let a := firstFrame arcs
    let u := firstFrame a
    let v := firstFrame (afterFrame a)
    let cost := afterFrame (afterFrame a)
    let acc' :=
      if !decide (decodeNat (frameAt u cs) = decodeNat (frameAt v cs)) then
        delimit cost ++ acc
      else
        acc
    stSelC cs (afterFrame arcs) acc'

private theorem length_stepSelC (s : List Bool) : (stepSelC s).length ≤ s.length + 3 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (firstFrame (afterFrame s))
  have h₄ := length_afterFrame_le (firstFrame (firstFrame (afterFrame s)))
  have h₅ := length_afterFrame_le (afterFrame (firstFrame (firstFrame (afterFrame s))))
  simp only [stepSelC]
  split
  · simp only [stSelC, List.length_append, length_delimit, List.length_nil]
    omega
  · split <;> simp only [stSelC, List.length_append, length_delimit] <;> omega

private theorem polyStepSelC : IsPolyTime stepSelC := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hcs := hF
  have hs₁ := hA
  have harcs := hs₁.comp hF
  have hacc := hs₁.comp hA
  have ha := harcs.comp hF
  have hu := ha.comp hF
  have hv := (ha.comp hA).comp hF
  have hcost := (ha.comp hA).comp hA
  have hdiff := polyNotB (polyNatEq (polyFrameAt hu hcs) (polyFrameAt hv hcs))
  have hacc' := polyIte hdiff (polyPack hcost hacc) hacc
  exact polyIte (harcs.comp polyIsEmpty)
    (polyPack hcs (polyPack (polyConst []) hacc))
    (polyPack hcs (polyPack (harcs.comp hA) hacc'))

private def selectCutCostsRaw (cs arcs : List Bool) : List Bool :=
  let init := stSelC cs arcs []
  afterFrame (afterFrame (stepSelC^[(bitEncode init).length + 1] init))

private theorem polySelectCutCostsRaw {cs arcs : List Bool → List Bool}
    (hcs : IsPolyTime cs) (harcs : IsPolyTime arcs) :
    IsPolyTime fun s => selectCutCostsRaw (cs s) (arcs s) := by
  have hinit : IsPolyTime fun s => stSelC (cs s) (arcs s) [] :=
    polyPack hcs (polyPack harcs (polyConst []))
  have hiter := IsPolyTime.iterate polyStepSelC 9 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepSelC t
    omega)
  exact (hinit.comp hiter).comp (polyAfterFrame.comp polyAfterFrame)

private theorem decodeNat_frameAt {cs : List Bool} {csL : List ℕ}
    (hcs : bitDecode (α := List ℕ) cs = some csL) (j : List Bool) :
    decodeNat (frameAt j cs) = csL.getD (decodeNat j) 0 := by
  rw [decode_list_nat] at hcs
  obtain ⟨cb, hcb, rfl⟩ := Option.map_eq_some_iff.mp hcs
  simp only [frameAt, hcb]
  exact (List.getD_map (f := decodeNat) (d := []) (l := cb) (n := decodeNat j)).symm

private def selCList (cs : List Bool) :
    List (List Bool) → List (List Bool) → List (List Bool)
  | [], acc => acc
  | a :: as, acc =>
      let u := firstFrame a
      let v := firstFrame (afterFrame a)
      let cost := afterFrame (afterFrame a)
      selCList cs as
        (if !decide (decodeNat (frameAt u cs) = decodeNat (frameAt v cs)) then
          cost :: acc
        else acc)

private theorem selCList_sum {cs : List Bool} {csL : List ℕ}
    (hcs : bitDecode (α := List ℕ) cs = some csL) :
    ∀ (ab : List (List Bool)) (arcs : List (ℕ × ℕ × ℕ)) (acc : List (List Bool)),
      List.Forall₂ (fun b a => bitDecode b = some a) ab arcs →
      ((selCList cs ab acc).map decodeNat).sum =
        cutCostSum csL arcs + (acc.map decodeNat).sum := by
  intro ab arcs acc hf
  induction hf generalizing acc with
  | nil => simp [selCList, cutCostSum]
  | @cons p a ab' rest hp _ ih =>
    obtain ⟨hu, hr⟩ := decode_pair_fields hp
    obtain ⟨hv, hc⟩ := decode_pair_fields hr
    have eu : decodeNat (firstFrame p) = a.1 := Option.some.inj hu
    have ev : decodeNat (firstFrame (afterFrame p)) = a.2.1 := Option.some.inj hv
    have ec : decodeNat (afterFrame (afterFrame p)) = a.2.2 := Option.some.inj hc
    simp only [selCList, ih, cutCostSum, List.filter_cons, decodeNat_frameAt hcs, eu, ev]
    by_cases hne : csL.getD a.1 0 = csL.getD a.2.1 0
    · simp only [hne, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ne_eq,
        not_true_eq_false, decide_false]
    · simp only [hne, decide_false, Bool.not_false, ↓reduceIte, ne_eq, not_false_eq_true,
        decide_true, List.map_cons, List.sum_cons, ec]
      omega

private theorem stepSelC_iterate (cs : List Bool) :
    ∀ (k : ℕ) (ab acc : List (List Bool)), ab.length ≤ k →
      stepSelC^[k] (stSelC cs (ab.map delimit).flatten (acc.map delimit).flatten) =
        stSelC cs [] ((selCList cs ab acc).map delimit).flatten := by
  intro k
  induction k with
  | zero =>
    intro ab acc h
    obtain rfl : ab = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [selCList]
  | succ k ih =>
    intro ab acc h
    rw [Function.iterate_succ_apply]
    cases ab with
    | nil =>
      have hfix : stepSelC (stSelC cs [] (acc.map delimit).flatten) =
          stSelC cs [] (acc.map delimit).flatten := by
        simp [stepSelC, stSelC]
      simpa [selCList, hfix] using ih [] acc (Nat.zero_le _)
    | cons a ab =>
      have hna : (delimit a ++ (ab.map delimit).flatten).isEmpty = false := by
        cases a <;> simp [delimit]
      have hs : stepSelC (stSelC cs ((a :: ab).map delimit).flatten (acc.map delimit).flatten) =
          stSelC cs (ab.map delimit).flatten
            (((if !decide (decodeNat (frameAt (firstFrame a) cs) =
                decodeNat (frameAt (firstFrame (afterFrame a)) cs)) then
              afterFrame (afterFrame a) :: acc else acc).map delimit).flatten) := by
        simp only [stepSelC, stSelC, List.map_cons, List.flatten_cons, firstFrame_delimit,
          afterFrame_delimit, hna, Bool.false_eq_true, ite_false]
        split <;> simp
      rw [hs, ih ab _ (by simp at h; omega)]
      rfl

private theorem decodeNat_sum_selectCutCostsRaw {cs arcs : List Bool} {csL : List ℕ}
    {arcsL : List (ℕ × ℕ × ℕ)} (hcs : bitDecode (α := List ℕ) cs = some csL)
    (harcs : bitDecode (α := List (ℕ × ℕ × ℕ)) arcs = some arcsL) :
    decodeNat (sumListRaw (selectCutCostsRaw cs arcs)) = cutCostSum csL arcsL := by
  change (undelimitBlocks arcs).bind (List.mapM bitDecode) = some arcsL at harcs
  obtain ⟨ab, hab, hm⟩ := Option.bind_eq_some_iff.mp harcs
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have earcs := blocks_decode_sound hab
  have hlen : ab.length ≤ (bitEncode (stSelC cs arcs [])).length + 1 := by
    have h1 := blocks_length_le hab
    rw [length_bitEncode_bits]
    simp only [stSelC, List.length_append, length_delimit, List.length_nil]
    omega
  unfold selectCutCostsRaw
  dsimp only
  have hnil : ([] : List Bool) = (([] : List (List Bool)).map delimit).flatten := rfl
  rw [earcs]
  conv_lhs => rw [hnil]
  rw [stepSelC_iterate cs _ ab [] (by rw [← earcs, ← hnil]; exact hlen)]
  simp only [stSelC, afterFrame_delimit, decodeNat_sumListRaw_frames,
    selCList_sum hcs ab arcsL [] hf, List.map_nil, List.sum_nil, Nat.add_zero]

/-! ### The raw verifier -/

private def arcWellFormedRaw (N a : List Bool) : Bool :=
  let u := firstFrame a
  let v := firstFrame (afterFrame a)
  let c := afterFrame (afterFrame a)
  decide (decodeNat u < decodeNat N) && decide (decodeNat v < decodeNat N) &&
    !decide (decodeNat u = decodeNat v) && !c.isEmpty

private def arcAcyclicRaw (cs a : List Bool) : Bool :=
  let u := firstFrame a
  let v := firstFrame (afterFrame a)
  !decide (decodeNat (frameAt v cs) < decodeNat (frameAt u cs))

/-- Block weight check for block label `b`, read on
`delimit (delimit B ++ delimit cs ++ ws) ++ b`. -/
private def blockWeightOkRaw (c b : List Bool) : Bool :=
  let B := firstFrame c
  let cs := firstFrame (afterFrame c)
  let ws := afterFrame (afterFrame c)
  !decide (decodeNat B < decodeNat (sumListRaw (selectWeightsRaw b cs ws)))

private def checkRaw (x w : List Bool) : Bool :=
  let N := firstFrame x
  let x₁ := afterFrame x
  let W := firstFrame x₁
  let x₂ := afterFrame x₁
  let A := firstFrame x₂
  let x₃ := afterFrame x₂
  let Bp := firstFrame x₃
  let Kp := afterFrame x₃
  frameCountEq N W &&
    allF (fun _ e => !e.isEmpty) [] W &&
    arcsNodupRaw A &&
    allF arcWellFormedRaw N A &&
    !Bp.isEmpty &&
    !Kp.isEmpty &&
    frameCountEq N w &&
    allF arcAcyclicRaw w A &&
    allF blockWeightOkRaw (delimit Bp ++ (delimit w ++ W)) w &&
    !decide (decodeNat Kp < decodeNat (sumListRaw (selectCutCostsRaw w A)))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := AcyclicPartitionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem checkRaw_eq {x w : List Bool} {i : AcyclicPartitionInstance} {cs : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some cs) :
    checkRaw x w = check i cs := by
  have hpos (p : List Bool) : (!p.isEmpty) = decide (0 < decodeNat p) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, ne_eq, decodeNat_eq_zero_iff]
  obtain ⟨n, ws, arcs, B, K⟩ := i
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hW, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hA, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hB, hK⟩ := decode_pair_fields hx₃
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have eB : decodeNat (firstFrame (afterFrame (afterFrame (afterFrame x)))) = B :=
    Option.some.inj hB
  have eK : decodeNat (afterFrame (afterFrame (afterFrame (afterFrame x)))) = K :=
    Option.some.inj hK
  simp only [checkRaw, check]
  rw [frameCountEq_decode hW, en,
    allF_decode (Q := fun w => decide (0 < w)) hW (fun e v he => by
      rw [hpos, Option.some.inj he]),
    arcsNodupRaw_eq hA,
    allF_decode (Q := arcWellFormed n) hA (fun p a hp => by
      obtain ⟨hu, hr⟩ := decode_pair_fields hp
      obtain ⟨hv, hc⟩ := decode_pair_fields hr
      simp only [arcWellFormedRaw, arcWellFormed, en, Option.some.inj hu, Option.some.inj hv,
        hpos, Option.some.inj hc]),
    hpos, eB, hpos, eK,
    frameCountEq_decode hw, en,
    allF_decode (Q := arcAcyclic cs) hA (fun p a hp => by
      obtain ⟨hu, hr⟩ := decode_pair_fields hp
      obtain ⟨hv, -⟩ := decode_pair_fields hr
      simp only [arcAcyclicRaw, arcAcyclic, decodeNat_frameAt hw, Option.some.inj hu,
        Option.some.inj hv]),
    allF_decode (Q := fun b => !decide (B < blockWeightSum b cs ws)) hw (fun b bVal hb => by
      simp only [blockWeightOkRaw, firstFrame_delimit, afterFrame_delimit, eB,
        decodeNat_sum_selectWeightsRaw hw hW, Option.some.inj hb]),
    decodeNat_sum_selectCutCostsRaw hw hA]

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hArcWf : IsPolyTime fun s => arcWellFormedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (hA.comp hF) hF)
      (polyNatLt ((hA.comp hA).comp hF) hF))
      (polyNotB (polyNatEq (hA.comp hF) ((hA.comp hA).comp hF))))
      (polyNotB (((hA.comp hA).comp hA).comp polyIsEmpty))
  have hArcAc : IsPolyTime fun s => arcAcyclicRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyNatLt (polyFrameAt ((hA.comp hA).comp hF) hF) (polyFrameAt (hA.comp hF) hF))
  have hBlk : IsPolyTime fun s => blockWeightOkRaw (firstFrame s) (afterFrame s) :=
    polyNotB (polyNatLt (hF.comp hF)
      ((polySelectWeightsRaw hA ((hF.comp hA).comp hF) ((hF.comp hA).comp hA)).comp polySumListRaw))
  have hN := hX.comp hF
  have hx₁ := hX.comp hA
  have hWs := hx₁.comp hF
  have hx₂ := hx₁.comp hA
  have hAs := hx₂.comp hF
  have hx₃ := hx₂.comp hA
  have hBp := hx₃.comp hF
  have hKp := hx₃.comp hA
  have c₁ := polyFrameCountEq hN hWs
  have c₂ := polyAllF (P := fun _ e => !e.isEmpty) (polyNotB (hA.comp polyIsEmpty))
    (polyConst []) hWs
  have c₃ := hAs.comp polyArcsNodupRaw
  have c₄ := polyAllF hArcWf hN hAs
  have c₅ := polyNotB (hBp.comp polyIsEmpty)
  have c₆ := polyNotB (hKp.comp polyIsEmpty)
  have c₇ := polyFrameCountEq hN hW
  have c₈ := polyAllF hArcAc hW hAs
  have c₉ := polyAllF hBlk (polyPack hBp (polyPack hW hWs)) hW
  have c₁₀ := polyNotB (polyNatLt hKp ((polySelectCutCostsRaw hW hAs).comp polySumListRaw))
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and c₁ c₂) c₃) c₄) c₅) c₆)
    c₇) c₈) c₉) c₁₀

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable AcyclicPartitionInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat
            (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hcert : PolyDecodable Certificate := polyDecodable_list polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Membership in NP -/

/-- **ACYCLIC PARTITION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem acyclicPartition_mem_NP :
    acyclicPartitionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := AcyclicPartitionInstance) x with
  | none =>
    simp [acyclicPartitionDec, verify, hx]
  | some i =>
    simp only [acyclicPartitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cs, hlen, hlt, hchk⟩ := check_complete hw hf
      have hn : i.1 ≤ x.length := hw.1.symm.le.trans (decoded_middle_list_length_le hx)
      refine ⟨bitEncode cs, ?_, ?_⟩
      · simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_one]
        exact bounded_nat_list_encode_length_le cs x.length (hlen.le.trans hn)
          (fun c hc => (hlt c hc).trans_le hn)
      · simp [verify, hx, bitDecode_bitEncode, checkRaw_eq hx (bitDecode_bitEncode cs), hchk]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some cs =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.AcyclicPartition
