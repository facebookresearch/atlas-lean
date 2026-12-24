/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition

/-!
# TOTAL TARDINESS belongs to NP

An instance is a list of jobs `(p_j, d_j)`, `j < n`, and a bound `K`. A certificate lists one
record `(j, c, t, x, s)` per position of a job order: the job `j`, a tag `c`, the time `t` at which
job `j` ends, its tardiness `x = t - d_j` (truncated at `0`), and the total tardiness `s` of the
jobs up to it. The check `check i rs` asks that

* there are `n` records;
* each record follows the one before it, the first one following the state `c = t = s = 0`: its
  job is below `n`, its tag is larger, `t` is the previous time plus `p_j`, `x = t - d_j`, and `s`
  is the previous total plus `x`; the last total is at most `K`;
* two records with the same job have the same tag. As the tags increase strictly, no job occurs
  twice, so the jobs of the records are an ordering of the `n` jobs.

* `check_sound`, `check_complete`: the jobs of a passing certificate form an ordering whose total
  tardiness is the last total, and the records of an ordering of total tardiness at most `K` pass
  the check; on an encoding `x` of the instance they take at most `54 (|x| + 1)²` bits
  (`length_recordsOf_le`).
* `checkRaw`: the verifier on bit strings. It asks that the instance and the certificate decode;
  sums are decided by the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck`, and the
  rest by the polynomial-time loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`;
  consecutive records are read in lockstep on the record list with an empty frame put in front and
  one at the end (`polyCheckRaw`). `checkRaw_eq` relates it to `check`.
* `totalTardiness_mem_NP`: TOTAL TARDINESS belongs to NP.

## Credits

The declarations of the first section are adapted from private declarations of other modules,
each named in its comment. The layout of the rest, a check on decoded instances read on raw bit
strings through `checkRaw_eq` and `polyCheckRaw`, and the final proof, including the reading of the
verifier on encoded pairs, follow `ConjunctiveBooleanQueryMemNP.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TotalTardiness

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Helpers adapted from other modules

Each declaration of this section adapts a private declaration of another module, named in its
comment. -/

-- A raw list that decodes is the concatenation of the self-delimiting forms of raw entries that
-- decode to its entries. Adapted from the private `blocks_of_decode` of `FrameLoop.lean`; the
-- private `frames_of_decode` of `MaximumWeightConnectedSubgraphMemNP.lean` has the same text.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs : List (List Bool), x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- The binary value of a bit string `p` has at most `|p| + 1` binary digits. Copy of the private
-- `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

/-! ### The check on decoded instances -/

-- The certificate: records `(j, c, t, x, s)` of a job `j`, a tag `c`, the time `t` at which job
-- `j` ends, its tardiness `x` and the total tardiness `s` up to it.
private abbrev Certificate := List (ℕ × ℕ × ℕ × ℕ × ℕ)

-- The tardiness `x` of a job with due date `d` that ends at time `t`: `x = 0` when `t < d`, and
-- `d + x = t` otherwise.
private def tardy (t d x : ℕ) : Bool :=
  if t < d then decide (x = 0) else decide (d + x = t)

private theorem tardy_eq_true {t d x : ℕ} : tardy t d x = true ↔ x = t - d := by
  unfold tardy
  split_ifs with h <;> simp only [decide_eq_true_eq] <;> omega

-- The record `r` follows a record with tag `c`, time `t` and total `s`.
private def stepOk (jobs : List (ℕ × ℕ)) (c t s : ℕ) (r : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (r.1 < jobs.length) && decide (c < r.2.1) &&
    decide (t + (jobs.getD r.1 (0, 0)).1 = r.2.2.1) &&
    tardy r.2.2.1 (jobs.getD r.1 (0, 0)).2 r.2.2.2.1 && decide (s + r.2.2.2.1 = r.2.2.2.2)

-- The records follow one another from a record with tag `c`, time `t` and total `s`, and the last
-- total is at most `K`.
private def chainOk (jobs : List (ℕ × ℕ)) (K : ℕ) : ℕ → ℕ → ℕ → Certificate → Bool
  | _, _, s, [] => !decide (K < s)
  | c, t, s, r :: rs => stepOk jobs c t s r && chainOk jobs K r.2.1 r.2.2.1 r.2.2.2.2 rs

-- The check of a certificate against a decoded instance.
private def check (i : TotalTardinessInstance) (rs : Certificate) : Bool :=
  decide (rs.length = i.1.length) &&
    rs.all (fun a => rs.all fun b => !decide (a.1 = b.1) || decide (a.2.1 = b.2.1)) &&
    chainOk i.1 i.2 0 0 0 rs

/-! ### Soundness -/

private theorem chainOk_sound (jobs : List (ℕ × ℕ)) (K : ℕ) :
    ∀ (c t s : ℕ) (rs : Certificate), chainOk jobs K c t s rs = true →
      (∀ r ∈ rs, r.1 < jobs.length) ∧ (c :: rs.map (·.2.1)).IsChain (· < ·) ∧
        ((rs.map (·.1)).foldl (TardinessStep jobs) (t, s)).2 ≤ K
  | c, t, s, [], h => by
    simp only [chainOk, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
    simp [h]
  | c, t, s, (j, c', t', x, s') :: rs, h => by
    simp only [chainOk, stepOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hj, hc⟩, ht⟩, hx⟩, hs⟩, hrest⟩ := h
    rw [tardy_eq_true] at hx
    obtain ⟨h₁, h₂, h₃⟩ := chainOk_sound jobs K _ _ _ rs hrest
    have hstep : TardinessStep jobs (t, s) j = (t', s') := by
      simp only [TardinessStep, Prod.mk.injEq]
      omega
    refine ⟨?_, ?_, ?_⟩
    · simpa [hj] using h₁
    · simpa [List.isChain_cons_cons, hc] using h₂
    · simpa [hstep] using h₃

-- Strictly increasing tags, equal for equal jobs, give distinct jobs.
private theorem nodup_of_tags {rs : Certificate} (hc : (0 :: rs.map (·.2.1)).IsChain (· < ·))
    (hrule : ∀ a ∈ rs, ∀ b ∈ rs, a.1 = b.1 → a.2.1 = b.2.1) : (rs.map (·.1)).Nodup := by
  have hp : (rs.map (·.2.1)).Pairwise (· < ·) := (List.isChain_iff_pairwise.mp hc).of_cons
  rw [List.pairwise_map] at hp
  rw [List.Nodup, List.pairwise_map]
  exact hp.imp_of_mem fun ha hb hlt heq => Nat.ne_of_lt hlt (hrule _ ha _ hb heq)

-- `n` distinct numbers below `n` are an ordering of `0, …, n - 1`.
private theorem perm_range {l : List ℕ} {n : ℕ} (hl : l.length = n) (hd : l.Nodup)
    (hlt : ∀ j ∈ l, j < n) : l.Perm (List.range n) :=
  (hd.subperm fun j hj => List.mem_range.mpr (hlt j hj)).perm_of_length_le (by simp [hl])

/-- **Soundness.** The jobs of a passing certificate are an ordering of total tardiness at most the
bound. -/
private theorem check_sound {i : TotalTardinessInstance} {rs : Certificate}
    (h : check i rs = true) : TotalTardinessFeasible i := by
  obtain ⟨jobs, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨hlen, hrule⟩, hchain⟩ := h
  obtain ⟨hlt, hc, hval⟩ := chainOk_sound jobs K 0 0 0 rs hchain
  have hv : TotalTardinessValue jobs (rs.map fun r => r.1) ≤ K := hval
  refine ⟨rs.map fun r => r.1, perm_range (by simpa using hlen) (nodup_of_tags hc
    fun a ha b hb hab => (hrule a ha b hb).resolve_left (not_not.mpr hab)) ?_, hv⟩
  intro j hj
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hj
  exact hlt r hr

/-! ### Completeness -/

-- The records of the job order `js`, run from time `t` and total `s`, with tags from `k` on.
private def recordsOf (jobs : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → List ℕ → Certificate
  | _, _, _, [] => []
  | k, t, s, j :: js =>
    (j, k, (TardinessStep jobs (t, s) j).1,
      (TardinessStep jobs (t, s) j).1 - (jobs.getD j (0, 0)).2, (TardinessStep jobs (t, s) j).2) ::
      recordsOf jobs (k + 1) (TardinessStep jobs (t, s) j).1 (TardinessStep jobs (t, s) j).2 js

private theorem map_fst_recordsOf (jobs : List (ℕ × ℕ)) (k t s : ℕ) (js : List ℕ) :
    (recordsOf jobs k t s js).map (·.1) = js := by
  induction js generalizing k t s <;> simp_all [recordsOf]

private theorem chainOk_recordsOf (jobs : List (ℕ × ℕ)) (K : ℕ) :
    ∀ (c k t s : ℕ) (js : List ℕ), c < k → (∀ j ∈ js, j < jobs.length) →
      (js.foldl (TardinessStep jobs) (t, s)).2 ≤ K →
        chainOk jobs K c t s (recordsOf jobs k t s js) = true
  | c, k, t, s, [], _, _, h => by
    simpa [recordsOf, chainOk] using h
  | c, k, t, s, j :: js, hck, hjs, h => by
    rw [recordsOf, chainOk]
    simp only [stepOk, Bool.and_eq_true, decide_eq_true_eq, tardy_eq_true]
    refine ⟨⟨⟨⟨⟨hjs j (by simp), hck⟩, by simp [TardinessStep]⟩, trivial⟩, by simp [TardinessStep]⟩,
      chainOk_recordsOf jobs K k (k + 1) _ _ js (by omega)
        (fun j' hj' => hjs j' (by simp [hj'])) (by simpa using h)⟩

/-- **Completeness.** The records of an ordering of total tardiness at most the bound pass the
check. -/
private theorem check_complete {i : TotalTardinessInstance} {order : List ℕ}
    (hp : order.Perm (List.range i.1.length)) (hv : TotalTardinessValue i.1 order ≤ i.2) :
    check i (recordsOf i.1 1 0 0 order) = true := by
  obtain ⟨jobs, K⟩ := i
  have hlt : ∀ j ∈ order, j < jobs.length := fun j hj => List.mem_range.mp (hp.subset hj)
  have hd : ((recordsOf jobs 1 0 0 order).map (·.1)).Nodup := by
    rw [map_fst_recordsOf]
    exact hp.nodup_iff.mpr List.nodup_range
  have hlen : (recordsOf jobs 1 0 0 order).length = jobs.length := by
    have := congrArg List.length (map_fst_recordsOf jobs 1 0 0 order)
    rw [List.length_map] at this
    rw [this, hp.length_eq, List.length_range]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨hlen, fun a ha b hb => ?_⟩, chainOk_recordsOf jobs K 0 1 0 0 order (by omega) hlt hv⟩
  by_cases hab : a.1 = b.1
  · exact Or.inr (by rw [List.inj_on_of_nodup_map hd ha hb hab])
  · exact Or.inl hab

/-! ### The check on raw bit strings -/

-- `a + b = c` for the binary values of three bit strings: the SUBSET-SUM verifier on the instance
-- with the numbers `a` and `b`, both selected, and the target `c`.
private def sumEq (a b c : List Bool) : Bool :=
  Cslib.Complexity.Karp.SSVerify.ssCheck
    (Cslib.Complexity.Karp.encodeSS [decodeNat a, decodeNat b] (decodeNat c)) [true, true]

-- The tardiness `x` of a job with due date `d` that ends at time `t`.
private def tardyRaw (t d x : List Bool) : Bool :=
  if decide (decodeNat t < decodeNat d) then x.isEmpty else sumEq d x t

-- The raw record `q = δ(j) δ(c) δ(t) δ(x) s` follows the raw record `p`, for the raw job list `J`:
-- its fields are `firstFrame q`, `firstFrame (afterFrame q)`, and so on.
private def stepRaw (J p q : List Bool) : Bool :=
  frameLt (firstFrame q) J &&
    decide (decodeNat (firstFrame (afterFrame p)) < decodeNat (firstFrame (afterFrame q))) &&
    sumEq (firstFrame (afterFrame (afterFrame p))) (firstFrame (frameAt (firstFrame q) J))
      (firstFrame (afterFrame (afterFrame q))) &&
    tardyRaw (firstFrame (afterFrame (afterFrame q))) (afterFrame (frameAt (firstFrame q) J))
      (firstFrame (afterFrame (afterFrame (afterFrame q)))) &&
    sumEq (afterFrame (afterFrame (afterFrame (afterFrame p))))
      (firstFrame (afterFrame (afterFrame (afterFrame q))))
      (afterFrame (afterFrame (afterFrame (afterFrame q))))

-- Consecutive frames `p` and `q` of the record list, read on the raw instance `X`; the empty frame
-- `q` after the last record asks that its total is at most the bound.
private def linkRaw (X p q : List Bool) : Bool :=
  if q.isEmpty then !decide (decodeNat (afterFrame X) <
      decodeNat (afterFrame (afterFrame (afterFrame (afterFrame p)))))
  else stepRaw (firstFrame X) p q

-- Two records with the same job have the same tag, read on `δ(a) b`.
private def distRaw (a b : List Bool) : Bool :=
  !decide (decodeNat (firstFrame a) = decodeNat (firstFrame b)) ||
    decide (decodeNat (firstFrame (afterFrame a)) = decodeNat (firstFrame (afterFrame b)))

-- The verifier on a raw instance `x` and a raw certificate `w`: both decode, and the check passes.
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := TotalTardinessInstance) x).isSome && (bitDecode (α := Certificate) w).isSome &&
    all2 (fun _ _ _ => true) [] w (firstFrame x) && allF (fun W a => allF distRaw a W) w w &&
    all2 linkRaw x (delimit [] ++ w) (w ++ delimit [])

/-! ### The raw check reads the decoded instance -/

private theorem sumEq_eq (a b c : List Bool) :
    sumEq a b c = decide (decodeNat a + decodeNat b = decodeNat c) := by
  rw [sumEq, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode, decide_eq_true_iff]
  simp [Cslib.Complexity.Karp.SSVerify.pick]

private theorem tardyRaw_eq (t d x : List Bool) :
    tardyRaw t d x = tardy (decodeNat t) (decodeNat d) (decodeNat x) := by
  unfold tardyRaw tardy
  by_cases h : decodeNat t < decodeNat d
  · simp only [h, decide_true, ite_true]
    cases x <;> simp [decodeNat_eq_zero_iff]
  · simp [h, sumEq_eq]

private theorem fields_of_decode {r : List Bool} {j c t x s : ℕ}
    (h : bitDecode r = some (j, c, t, x, s)) :
    decodeNat (firstFrame r) = j ∧ decodeNat (firstFrame (afterFrame r)) = c ∧
      decodeNat (firstFrame (afterFrame (afterFrame r))) = t ∧
      decodeNat (firstFrame (afterFrame (afterFrame (afterFrame r)))) = x ∧
      decodeNat (afterFrame (afterFrame (afterFrame (afterFrame r)))) = s := by
  obtain ⟨q₁, r₁, rfl, e₁, h₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  obtain ⟨q₂, r₂, rfl, e₂, h₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h₁
  obtain ⟨q₃, r₃, rfl, e₃, h₃⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h₂
  obtain ⟨q₄, r₄, rfl, e₄, e₅⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h₃
  simp only [firstFrame_delimit, afterFrame_delimit]
  exact ⟨Option.some.inj e₁, Option.some.inj e₂, Option.some.inj e₃, Option.some.inj e₄,
    Option.some.inj e₅⟩

private theorem job_fields {J : List Bool} {jobs : List (ℕ × ℕ)} (hJ : bitDecode J = some jobs)
    {q : List Bool} (hq : decodeNat q < jobs.length) :
    decodeNat (firstFrame (frameAt q J)) = (jobs.getD (decodeNat q) (0, 0)).1 ∧
      decodeNat (afterFrame (frameAt q J)) = (jobs.getD (decodeNat q) (0, 0)).2 := by
  have h := frameAt_decode hJ hq
  rw [List.getD_eq_getElem _ _ hq]
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact ⟨Option.some.inj h₁, Option.some.inj h₂⟩

private theorem stepRaw_eq {J p q : List Bool} {jobs : List (ℕ × ℕ)} {c t s : ℕ}
    {r : ℕ × ℕ × ℕ × ℕ × ℕ} (hJ : bitDecode J = some jobs)
    (hc : decodeNat (firstFrame (afterFrame p)) = c)
    (ht : decodeNat (firstFrame (afterFrame (afterFrame p))) = t)
    (hs : decodeNat (afterFrame (afterFrame (afterFrame (afterFrame p)))) = s)
    (hq : bitDecode q = some r) : stepRaw J p q = stepOk jobs c t s r := by
  obtain ⟨j, c', t', x', s'⟩ := r
  obtain ⟨hj, hc', ht', hx', hs'⟩ := fields_of_decode hq
  unfold stepRaw stepOk
  dsimp only
  rw [frameLt_decode hJ, hj]
  by_cases hlt : j < jobs.length
  · obtain ⟨hp, hd⟩ := job_fields hJ (q := firstFrame q) (by rw [hj]; exact hlt)
    rw [hj] at hp hd
    rw [sumEq_eq, sumEq_eq, tardyRaw_eq, hp, hd, hc, ht, hs, hc', ht', hx', hs']
  · simp [hlt]

private theorem distRaw_eq {a b : List Bool} {ra rb : ℕ × ℕ × ℕ × ℕ × ℕ}
    (ha : bitDecode a = some ra) (hb : bitDecode b = some rb) :
    distRaw a b = (!decide (ra.1 = rb.1) || decide (ra.2.1 = rb.2.1)) := by
  obtain ⟨hja, hca, -⟩ := fields_of_decode ha
  obtain ⟨hjb, hcb, -⟩ := fields_of_decode hb
  rw [distRaw, hja, hca, hjb, hcb]

-- The links between consecutive frames of `p :: bs` and `bs ++ [[]]` read the chain of records.
private theorem links_eq {x : List Bool} {jobs : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (jobs, K)) {bs : List (List Bool)} {rs : Certificate}
    (hf : List.Forall₂ (fun b r => bitDecode b = some r) bs rs) :
    ∀ (p : List Bool) (c t s : ℕ), decodeNat (firstFrame (afterFrame p)) = c →
      decodeNat (firstFrame (afterFrame (afterFrame p))) = t →
      decodeNat (afterFrame (afterFrame (afterFrame (afterFrame p)))) = s →
        ((p :: bs).zip (bs ++ [[]])).all (fun e => linkRaw x e.1 e.2) =
          chainOk jobs K c t s rs := by
  obtain ⟨hJ, hK⟩ := decode_pair_fields hx
  induction hf with
  | nil =>
    intro p c t s _ _ hs
    have hK' : decodeNat (afterFrame x) = K := Option.some.inj hK
    simp [linkRaw, chainOk, hs, hK']
  | @cons b r bs rs hb _ ih =>
    intro p c t s hc ht hs
    obtain ⟨pp, rr, hbe, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hb
    have hne : b.isEmpty = false := by
      rw [hbe]
      cases pp <;> rfl
    obtain ⟨-, hc', ht', -, hs'⟩ := fields_of_decode hb
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, ih b _ _ _ hc' ht' hs', chainOk]
    simp only [linkRaw, hne, Bool.false_eq_true, ite_false]
    rw [stepRaw_eq hJ hc ht hs hb]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : TotalTardinessInstance} {rs : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) : checkRaw x w = check i rs := by
  obtain ⟨jobs, K⟩ := i
  obtain ⟨hJ, -⟩ := decode_pair_fields hx
  have hlen := all2_decode (P := fun _ _ _ => true) (Q := fun _ _ => true) (c := [])
    hw hJ fun _ _ _ _ _ _ => rfl
  have hdist := allF_decode (P := fun W a => allF distRaw a W)
    (Q := fun a => rs.all fun b => !decide (a.1 = b.1) || decide (a.2.1 = b.2.1)) (c := w) hw
    fun b a hb => allF_decode (Q := fun b' => !decide (a.1 = b'.1) || decide (a.2.1 = b'.2.1)) hw
      fun b' a' hb' => distRaw_eq hb hb'
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode hw
  have h₁ : delimit [] ++ (bs.map delimit).flatten = (([] :: bs).map delimit).flatten := rfl
  have h₂ : (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten := by
    simp
  have hz : ((rs.zip jobs).all fun _ => true) = true := List.all_eq_true.mpr fun _ _ => rfl
  unfold checkRaw check
  rw [hx, hw, hlen, hdist, h₁, h₂, all2_frames, links_eq hx hf [] 0 0 0 rfl rfl rfl, hz]
  simp

/-! ### The raw check is polynomial-time -/

private theorem polySumEq {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) : IsPolyTime fun s => sumEq (a s) (b s) (c s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  -- The instance is written with the canonical binary codes of the three payloads.
  have hi := polyPack (hc.comp hn) (polyPack (ha.comp hn) ((hb.comp hn).comp polyDelimit))
  convert (polyPair hi (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck
    using 1
  funext s
  simp [sumEq, Cslib.Complexity.Karp.encodeSS, normalizeNat_eq_encode_decode]

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- The fields of a raw record: the job, the tag, the time, the tardiness and the total.
  have hc := hA.comp hF
  have ht := (hA.comp hA).comp hF
  have hx := ((hA.comp hA).comp hA).comp hF
  have hs := ((hA.comp hA).comp hA).comp hA
  -- On `δ(X) δ(p) q`: the job list of `X`, the frame `p`, the frame `q` and the job of `q`.
  have hJ := hF.comp hF
  have hP := hA.comp hF
  have hQ := hA.comp hA
  have hjq := hQ.comp hF
  have hfr := polyFrameAt hjq hJ
  have hStep : IsPolyTime fun s => stepRaw (firstFrame (firstFrame s)) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameLt hjq hJ) (polyNatLt (hP.comp hc) (hQ.comp hc)))
      (polySumEq (hP.comp ht) (hfr.comp hF) (hQ.comp ht)))
      (polyIteB (polyNatLt (hQ.comp ht) (hfr.comp hA)) ((hQ.comp hx).comp polyIsEmpty)
        (polySumEq (hfr.comp hA) (hQ.comp hx) (hQ.comp ht))))
      (polySumEq (hP.comp hs) (hQ.comp hx) (hQ.comp hs))
  have hLink : IsPolyTime fun s => linkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyIteB (hQ.comp polyIsEmpty) (polyNotB (polyNatLt (hF.comp hA) (hP.comp hs))) hStep
  have hDist : IsPolyTime fun s => distRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq (hF.comp hF) (hA.comp hF)))
      (polyNatEq (hF.comp hc) (hA.comp hc))
  have hinst : PolyDecodable TotalTardinessInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)) polyDecodable_nat
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat))))
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hinst _ hX) (hcert _ hW))
    (polyAll2 (P := fun _ _ _ => true) (polyHead (polyConst [true])) (polyConst []) hW
      (hX.comp hF)))
    (polyAllF (P := fun W a => allF distRaw a W) (polyAllF hDist hA hF) hW hW))
    (polyAll2 hLink hX (polyPack (polyConst []) hW) (polyAppend hW (polyConst (delimit []))))

/-! ### The certificate is short -/

private theorem length_bitEncode_record (r : ℕ × ℕ × ℕ × ℕ × ℕ) :
    (bitEncode r).length = 2 * r.1.size + 1 + (2 * r.2.1.size + 1 + (2 * r.2.2.1.size + 1 +
      (2 * r.2.2.2.1.size + 1 + r.2.2.2.2.size))) := by
  obtain ⟨a, b, c, d, e⟩ := r
  change (delimit (bitEncode a) ++ (delimit (bitEncode b) ++ (delimit (bitEncode c) ++
    (delimit (bitEncode d) ++ bitEncode e)))).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]

-- With processing times at most `B` and `t + |js| B ≤ T`, the records of `js` have times and
-- tardinesses at most `T` and totals at most `s + |js| T`.
private theorem fields_recordsOf_le (jobs : List (ℕ × ℕ)) {B T : ℕ}
    (hB : ∀ j, (jobs.getD j (0, 0)).1 ≤ B) :
    ∀ (k t s : ℕ) (js : List ℕ), t + js.length * B ≤ T → ∀ r ∈ recordsOf jobs k t s js,
      r.1 ∈ js ∧ r.2.1 < k + js.length ∧ r.2.2.1 ≤ T ∧ r.2.2.2.1 ≤ T ∧
        r.2.2.2.2 ≤ s + js.length * T
  | _, _, _, [], _, r, hr => by simp [recordsOf] at hr
  | k, t, s, j :: js, hT, r, hr => by
    have hj := hB j
    simp only [List.length_cons, add_mul, one_mul] at hT ⊢
    rw [recordsOf, List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp only [TardinessStep, List.mem_cons, true_or, true_and]
      omega
    · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := fields_recordsOf_le jobs (T := T) hB (k + 1)
        (TardinessStep jobs (t, s) j).1 (TardinessStep jobs (t, s) j).2 js
        (by simp only [TardinessStep]; omega) r hr
      simp only [TardinessStep] at h₅
      exact ⟨List.mem_cons_of_mem _ h₁, by omega, h₃, h₄, by omega⟩

/-- **The certificate is short.** The records of an ordering of the jobs of an instance encoded by
`x` take at most `54 (|x| + 1)²` bits. -/
private theorem length_recordsOf_le {x : List Bool} {jobs : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (jobs, K)) {order : List ℕ}
    (hp : order.Perm (List.range jobs.length)) :
    (bitEncode (recordsOf jobs 1 0 0 order)).length ≤ 54 * (x.length + 1) ^ 2 := by
  have hn : jobs.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  -- Every processing time has at most `|x|` binary digits.
  have hB : ∀ j, (jobs.getD j (0, 0)).1 ≤ 2 ^ x.length := by
    obtain ⟨Jp, Kp, hxe, hJp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
    have hJl : Jp.length ≤ x.length := by
      rw [hxe, List.length_append, length_delimit]
      omega
    have hsum := sum_le_of_decode (fun pd : ℕ × ℕ => pd.1.size) (fun b a hb => by
      obtain ⟨pp, rr, hbe, hpp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts
        (a := a.1) (b := a.2) hb
      have h₁ : decodeNat pp = a.1 := Option.some.inj hpp
      have h₂ := size_decodeNat_le pp
      rw [h₁] at h₂
      rw [hbe, List.length_append, length_delimit]
      omega) hJp
    intro j
    by_cases hj : j < jobs.length
    · rw [List.getD_eq_getElem _ _ hj]
      have hmem : jobs[j].1.size ∈ jobs.map (fun pd : ℕ × ℕ => pd.1.size) :=
        List.mem_map.mpr ⟨jobs[j], List.getElem_mem hj, rfl⟩
      have hle := List.le_sum_of_mem hmem
      exact (Nat.size_le.mp (by omega)).le
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.zero_le _
  have hlen : order.length = jobs.length := by rw [hp.length_eq, List.length_range]
  have hrs : (recordsOf jobs 1 0 0 order).length = jobs.length := by
    have := congrArg List.length (map_fst_recordsOf jobs 1 0 0 order)
    rw [List.length_map] at this
    rw [this, hlen]
  have hf := fields_recordsOf_le jobs (T := jobs.length * 2 ^ x.length) hB 1 0 0 order
    (by rw [hlen]; omega)
  -- Every field is at most `2 ^ (3 |x|)`, so it has at most `3 |x| + 1` binary digits.
  set W := 2 ^ x.length with hW
  have hLW : x.length < W := Nat.lt_two_pow_self
  have hW0 : 0 < W := by positivity
  have hcube : W * W * W < 2 ^ (3 * x.length + 1) := by
    have : 2 ^ (3 * x.length + 1) = W * W * W * 2 := by
      rw [hW, ← pow_add, ← pow_add, pow_succ]
      ring_nf
    rw [this]
    have := Nat.mul_pos (Nat.mul_pos hW0 hW0) hW0
    omega
  have hsize : ∀ v, v ≤ W * W * W → v.size ≤ 3 * x.length + 1 :=
    fun v hv => Nat.size_le.mpr (lt_of_le_of_lt hv hcube)
  have hnW : jobs.length ≤ W := by omega
  have hWW : W ≤ W * W := Nat.le_mul_of_pos_right W hW0
  have hWWW : W * W ≤ W * W * W := Nat.le_mul_of_pos_right (W * W) hW0
  have hnB : jobs.length * W ≤ W * W := Nat.mul_le_mul_right W hnW
  have hnnB : jobs.length * (jobs.length * W) ≤ W * W * W := by
    calc jobs.length * (jobs.length * W) ≤ W * (W * W) :=
          Nat.mul_le_mul hnW hnB
      _ = W * W * W := by ring
  have hrec : ∀ r ∈ recordsOf jobs 1 0 0 order, (bitEncode r).length ≤ 27 * x.length + 13 := by
    intro r hr
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hf r hr
    have hr1 : r.1 < jobs.length := List.mem_range.mp (hp.subset h₁)
    rw [hlen] at h₂ h₅
    have s₁ := hsize r.1 (by omega)
    have s₂ := hsize r.2.1 (by omega)
    have s₃ := hsize r.2.2.1 (by omega)
    have s₄ := hsize r.2.2.2.1 (by omega)
    have s₅ := hsize r.2.2.2.2 (by omega)
    rw [length_bitEncode_record]
    omega
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.length_flatMap]
  have hsum : ((recordsOf jobs 1 0 0 order).map fun r => (delimit (bitEncode r)).length).sum ≤
      (recordsOf jobs 1 0 0 order).length * (54 * x.length + 27) := by
    have := List.sum_le_length_nsmul ((recordsOf jobs 1 0 0 order).map fun r =>
      (delimit (bitEncode r)).length) (54 * x.length + 27) (by
        intro m hm
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
        have := hrec r hr
        rw [length_delimit]
        omega)
    simpa using this
  rw [hrs] at hsum
  have : jobs.length * (54 * x.length + 27) ≤ 54 * (x.length + 1) ^ 2 := by
    nlinarith
  omega

/-- **TOTAL TARDINESS belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem totalTardiness_mem_NP :
    totalTardinessDec ∈ Cslib.Complexity.NP := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine ⟨Polynomial.C 54 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2,
    polyFromRaw (polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun q => ?_,
    fun x => ?_⟩
  · -- The verifier read on the encoding `δ(x̄) w̄` of a pair of bit strings.
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  cases hx : bitDecode (α := TotalTardinessInstance) x with
  | none => simp [totalTardinessDec, hx, checkRaw]
  | some i =>
    obtain ⟨jobs, K⟩ := i
    simp only [totalTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨order, hp, hv⟩
      refine ⟨bitEncode (recordsOf jobs 1 0 0 order), ?_, ?_⟩
      · simpa using length_recordsOf_le hx hp
      · rw [checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hp hv
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [checkRaw, hw] at hv
      | some rs =>
        rw [checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.TotalTardiness
