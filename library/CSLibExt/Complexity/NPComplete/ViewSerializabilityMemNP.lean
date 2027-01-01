/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ViewSerializabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# VIEW SERIALIZABILITY belongs to NP

An instance `(n, S)` asks whether the schedule `S` of single-variable reads and writes by
transactions `0, ..., n - 1` is view serializable
(`CSLibExt.Complexity.NPComplete.ViewSerializabilityDefs`), that is, whether some serial schedule
`serial S π` of the same transactions agrees with `S` on the final symbolic value of every variable
and on the symbolic value obtained by every read.

Because every write at step `k` of transaction `t` produces an uninterpreted function term
`Value.app t k args` tagged by `(t, k)` and every transaction keeps its steps in order in
`serial S π`, `S` and `serial S π` agree in this sense if and only if every read has the same source
in both and every variable has the same final write in both (`agree_iff`, for a list `π` without
repetition that contains every transaction acting in `S`). In particular, the verifier never
constructs symbolic value trees or the schedule `serial S π`.

A certificate is a list `L` of transactions. The check `check` asks that `L` has no repetition, that
its entries are below `n`, that every action of `S` belongs to a transaction in `L`, and that, for
all positions `p` and `q` of `S`,

* if `p` is a read, then `q` is the last write before `p` of the variable of `p` in the order of `S`
  if and only if it is so in the serial order, which compares the places in `L` of the transactions
  first and the positions in `S` second;
* `q` is the last write of the variable of `p` in the order of `S` if and only if it is so in the
  serial order.

Transactions with no action in `S` contribute nothing to `serial S π`, so the certificate that
`check_complete` builds lists only transactions acting in `S`, and it has at most `S.length` entries
even when the transaction count `n`, which is written in binary, is exponential in the input length.

* `check_sound`, `check_complete`: an instance with a certificate that passes the check is well
  formed and view serializable, and every well-formed view-serializable instance has a certificate
  that passes the check and has an encoding of at most `ℓ (2 ℓ + 1)` bits, where `ℓ` is the length
  of the encoding of the instance.
* `viewSerializability_mem_NP`: VIEW SERIALIZABILITY belongs to NP, by the general theorem
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` for verifiers on decoded values.

The reads-from and final-write certificate and polynomial-time verification are derived here. For
the problem statement and schedule semantics, see `ViewSerializabilityDefs` and:
D. S. Johnson, *The NP-completeness column: an ongoing guide*, J. Algorithms 4 (1983), 286-300,
doi:10.1016/0196-6774(83)90028-7, Section 3 (not read; unverified);
M. Yannakakis, *Serializability by locking*, J. ACM 31 (1984), 227-244,
doi:10.1145/62.322425 (not read; unverified);
C. H. Papadimitriou, *The serializability of concurrent database updates*, J. ACM 26 (1979),
631-653, doi:10.1145/322154.322158 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ViewSerializability

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (PolyDecodable polyDecodable_nat polyDecodable_bool polyDecodable_prod
  polyDecodable_list)
open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
  (Value Schedule MultiversionSerializabilityInstance WellFormed action standard stepValue values
    finalValue serial)

/-! ### Schedule semantics and serial position bijection -/

-- Value at position `p` of `S` under the standard interpretation.
private def valAt (S : Schedule) (p : ℕ) : Value :=
  (values S (standard S)).getD p (.init 0)

-- Actions of transaction `t` in `S`, in schedule order.
private def txnBlock (S : Schedule) (t : ℕ) : Schedule :=
  S.filter fun a => a.1 == t

-- Number of earlier actions of transaction `(action S p).1` before position `p`.
private def stepIdx (S : Schedule) (p : ℕ) : ℕ :=
  ((S.take p).filter fun a => a.1 == (action S p).1).length

-- Starting index of transaction `t`'s block inside `serial S π`.
private def blockOffset (S : Schedule) (π : List ℕ) (t : ℕ) : ℕ :=
  ((π.take (π.idxOf t)).map fun u => (txnBlock S u).length).sum

-- Position in `serial S π` corresponding to position `p` in `S`.
private def serialPos (S : Schedule) (π : List ℕ) (p : ℕ) : ℕ :=
  blockOffset S π (action S p).1 + stepIdx S p

-- Appending one value per step in `foldl` keeps the initial prefix and adds `L.length` entries.
private theorem foldl_step_prefix (S : Schedule) (V : ℕ → Option ℕ) (L : Schedule)
    (acc : List Value) :
    (L.foldl (fun vs a => vs ++ [stepValue S V vs a]) acc).take acc.length = acc ∧
      (L.foldl (fun vs a => vs ++ [stepValue S V vs a]) acc).length = acc.length + L.length := by
  induction L generalizing acc with
  | nil => exact ⟨List.take_length, by simp⟩
  | cons a L ih =>
    obtain ⟨ht, hl⟩ := ih (acc ++ [stepValue S V acc a])
    simp only [List.length_append, List.length_singleton] at ht hl
    refine ⟨?_, by rw [List.foldl_cons, hl, List.length_cons]; omega⟩
    rw [List.foldl_cons]
    have h1 := congrArg (List.take acc.length) ht
    rw [List.take_take, min_eq_left (Nat.le_succ _), List.take_append, List.take_length,
      Nat.sub_self, List.take_zero, List.append_nil] at h1
    exact h1

private theorem values_length (S : Schedule) (V : ℕ → Option ℕ) :
    (values S V).length = S.length := by
  simpa [values] using (foldl_step_prefix S V S []).2

private theorem valAt_step {S : Schedule} {p : ℕ} (hp : p < S.length) :
    valAt S p = stepValue S (standard S) ((values S (standard S)).take p) (action S p) := by
  let F := fun vs a => vs ++ [stepValue S (standard S) vs a]
  let v := (S.take p).foldl F []
  have hvlen : v.length = p := by
    have h := (foldl_step_prefix S (standard S) (S.take p) []).2
    rw [List.length_nil, Nat.zero_add, List.length_take, min_eq_left hp.le] at h
    exact h
  have hS : S = S.take p ++ action S p :: S.drop (p + 1) := by
    rw [action, List.getD_eq_getElem _ _ hp, ← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hvals : values S (standard S) =
      (S.drop (p + 1)).foldl F (v ++ [stepValue S (standard S) v (action S p)]) := by
    change S.foldl F [] = _
    conv_lhs => rw [hS]
    rw [List.foldl_append, List.foldl_cons]
  have htake1 : (values S (standard S)).take (p + 1) =
      v ++ [stepValue S (standard S) v (action S p)] := by
    have h := (foldl_step_prefix S (standard S) (S.drop (p + 1))
      (v ++ [stepValue S (standard S) v (action S p)])).1
    simpa [hvals, hvlen] using h
  have htake0 : (values S (standard S)).take p = v := by
    have h := congrArg (List.take p) htake1
    rw [List.take_take, min_eq_left (Nat.le_succ _), List.take_append, hvlen,
      List.take_of_length_le hvlen.le, Nat.sub_self, List.take_zero, List.append_nil] at h
    exact h
  have hget := congrArg (fun l => l[p]?) htake1
  rw [List.getElem?_take_of_lt (Nat.lt_succ_self p),
    List.getElem?_append_right hvlen.le, hvlen, Nat.sub_self] at hget
  rw [htake0, valAt, List.getD_eq_getElem?_getD, hget]
  rfl

private theorem valAt_read {S : Schedule} {p : ℕ} (hp : p < S.length)
    (hr : (action S p).2.2 = false) :
    valAt S p = match standard S p with
      | none => .init (action S p).2.1
      | some q => valAt S q := by
  rw [valAt_step hp, stepValue, hr]
  have hlen : ((values S (standard S)).take p).length = p := by
    rw [List.length_take, values_length, min_eq_left hp.le]
  rw [hlen]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hq : standard S p with
  | none => rfl
  | some q =>
    have hqmem : q ∈ (List.range p).filter fun r =>
        (action S r).2.2 && (action S r).2.1 == (action S p).2.1 := by
      obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hq
      simp [hl]
    have hqp : q < p := List.mem_range.mp (List.mem_filter.mp hqmem).1
    have hqS : q < (values S (standard S)).length := by
      rw [values_length]; exact hqp.trans hp
    dsimp only [valAt]
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hqp), List.getElem_take,
      List.getD_eq_getElem _ _ hqS]

private theorem valAt_write {S : Schedule} {p : ℕ} (hp : p < S.length)
    (hw : (action S p).2.2 = true) :
    valAt S p = .app (action S p).1 (stepIdx S p)
      (((List.range p).filter fun q =>
        (action S q).1 == (action S p).1 && !(action S q).2.2).map (valAt S)) := by
  rw [valAt_step hp, stepValue, hw]
  have hlen : ((values S (standard S)).take p).length = p := by
    rw [List.length_take, values_length, min_eq_left hp.le]
  rw [hlen]
  simp only [↓reduceIte, stepIdx]
  congr 1
  apply List.map_congr_left
  intro q hq
  have hqp : q < p := List.mem_range.mp (List.mem_filter.mp hq).1
  have hqS : q < (values S (standard S)).length := by
    rw [values_length]; exact hqp.trans hp
  rw [valAt, List.getD_eq_getElem _ _ (by rw [hlen]; exact hqp), List.getElem_take,
    List.getD_eq_getElem _ _ hqS]

-- Characterization of `getLast?` on a filtered range.
private theorem filter_range_getLast?_some {n : ℕ} {P : ℕ → Bool} {q : ℕ} :
    ((List.range n).filter P).getLast? = some q ↔
      q < n ∧ P q = true ∧ ∀ q', q < q' → q' < n → P q' = false := by
  have hpw : ((List.range n).filter P).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter P
  constructor
  · intro h
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp h
    have hqmem : q ∈ (List.range n).filter P := by simp [hl]
    obtain ⟨hqn, hPq⟩ := List.mem_filter.mp hqmem
    refine ⟨List.mem_range.mp hqn, hPq, fun q' hqq' hq'n => ?_⟩
    by_contra hPq'
    have hPq't : P q' = true := by cases h : P q' <;> simp_all
    have hq'mem : q' ∈ l ++ [q] := hl ▸ List.mem_filter.mpr ⟨List.mem_range.mpr hq'n, hPq't⟩
    rw [hl] at hpw
    rcases List.mem_append.mp hq'mem with hq'l | hq'r
    · have := List.pairwise_append.mp hpw |>.2.2 q' hq'l q (by simp)
      omega
    · simp only [List.mem_singleton] at hq'r
      omega
  · rintro ⟨hqn, hPq, hmax⟩
    have hne : (List.range n).filter P ≠ [] :=
      List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hqn, hPq⟩)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne)
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hr
    have hrmem : r ∈ (List.range n).filter P := by simp [hl]
    obtain ⟨hrn, hPr⟩ := List.mem_filter.mp hrmem
    have hrn' := List.mem_range.mp hrn
    have hqr : q ≤ r := by
      have hqmem : q ∈ l ++ [r] := hl ▸ List.mem_filter.mpr ⟨List.mem_range.mpr hqn, hPq⟩
      rw [hl] at hpw
      rcases List.mem_append.mp hqmem with hql | hqr'
      · exact (List.pairwise_append.mp hpw |>.2.2 q hql r (by simp)).le
      · simp only [List.mem_singleton] at hqr'; omega
    have hreq : q = r := by
      by_contra hne'
      have := hmax r (by omega) hrn'
      rw [this] at hPr
      exact Bool.false_ne_true hPr
    rwa [hreq]

private theorem stepIdx_lt_and_getElem {S : Schedule} {p : ℕ} (hp : p < S.length) :
    stepIdx S p < (txnBlock S (action S p).1).length ∧
      (txnBlock S (action S p).1)[stepIdx S p]? = some (action S p) := by
  have hS : S = S.take p ++ action S p :: S.drop (p + 1) := by
    rw [action, List.getD_eq_getElem _ _ hp, ← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hblk : txnBlock S (action S p).1 =
      ((S.take p).filter fun a => a.1 == (action S p).1) ++
        action S p :: ((S.drop (p + 1)).filter fun a => a.1 == (action S p).1) := by
    unfold txnBlock
    conv => lhs; arg 2; rw [hS]
    simp [List.filter_append]
  refine ⟨?_, ?_⟩
  · rw [hblk, List.length_append, List.length_cons, stepIdx]; omega
  · rw [hblk, stepIdx, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl

private theorem stepIdx_strictMono {S : Schedule} {p₁ p₂ : ℕ} (h12 : p₁ < p₂)
    (h2 : p₂ < S.length) (ht : (action S p₁).1 = (action S p₂).1) :
    stepIdx S p₁ < stepIdx S p₂ := by
  have h1 : p₁ < S.length := h12.trans h2
  have hpre : S.take p₂ = S.take p₁ ++ action S p₁ :: (S.drop (p₁ + 1)).take (p₂ - (p₁ + 1)) := by
    have h₁ : S.take p₂ = S.take (p₁ + 1) ++ (S.drop (p₁ + 1)).take (p₂ - (p₁ + 1)) := by
      have := List.take_append_drop (p₁ + 1) (S.take p₂)
      rw [List.take_take, min_eq_left (by omega : p₁ + 1 ≤ p₂), List.drop_take] at this
      exact this.symm
    rw [h₁, List.take_succ_eq_append_getElem h1, action, List.getD_eq_getElem _ _ h1,
      List.append_assoc, List.singleton_append]
  simp only [stepIdx, ← ht]
  rw [hpre, List.filter_append, List.filter_cons]
  simp only [beq_self_eq_true, ↓reduceIte, List.length_append, List.length_cons]
  omega

private theorem serial_split (S : Schedule) {π : List ℕ} {t : ℕ} (ht : t ∈ π) :
    serial S π = serial S (π.take (π.idxOf t)) ++ txnBlock S t ++
      serial S (π.drop (π.idxOf t + 1)) := by
  have hi : π.idxOf t < π.length := List.idxOf_lt_length_iff.mpr ht
  have hπ : π = π.take (π.idxOf t) ++ t :: π.drop (π.idxOf t + 1) := by
    have h := List.take_append_drop (π.idxOf t) π
    rw [List.drop_eq_getElem_cons hi, List.getElem_idxOf hi] at h
    exact h.symm
  unfold serial txnBlock
  conv_lhs => rw [hπ]
  simp [List.flatMap_append, List.append_assoc]

private theorem serial_length_prefix (S : Schedule) (π : List ℕ) (t : ℕ) :
    (serial S (π.take (π.idxOf t))).length = blockOffset S π t := by
  simp [serial, blockOffset, txnBlock, List.length_flatMap]

private theorem serial_length_eq {S : Schedule} {π : List ℕ} (hnd : π.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ π) : (serial S π).length = S.length := by
  induction S with
  | nil =>
    simp only [serial, List.filter_nil, List.length_nil, List.length_flatMap]
    induction π with
    | nil => rfl
    | cons _ _ ih => simp
  | cons a S ih =>
    have ha : a.1 ∈ π := hmem a (by simp)
    have hS : ∀ b ∈ S, b.1 ∈ π := fun b hb => hmem b (by simp [hb])
    have hadd : ∀ l : List ℕ, l.Nodup → a.1 ∈ l →
        (serial (a :: S) l).length = (serial S l).length + 1 := by
      intro l hl hmeml
      induction l with
      | nil => simp at hmeml
      | cons t l ihl =>
        obtain ⟨htl, hnd'⟩ := List.nodup_cons.mp hl
        simp only [serial, List.flatMap_cons, List.length_append]
        by_cases hat : a.1 = t
        · subst hat
          have heq : ∀ u ∈ l, ((a :: S).filter fun b => b.1 == u) = S.filter fun b => b.1 == u := by
            intro u hu
            have hne : a.1 ≠ u := fun h => htl (h ▸ hu)
            simp [hne]
          have hfl : (l.flatMap fun u => (a :: S).filter fun b => b.1 == u) =
              l.flatMap fun u => S.filter fun b => b.1 == u :=
            List.flatMap_congr heq
          rw [hfl, List.filter_cons]
          simp [Nat.add_right_comm]
        · have hmem' : a.1 ∈ l := (List.mem_cons.mp hmeml).resolve_left hat
          have hrec := ihl hnd' hmem'
          simp only [serial] at hrec
          rw [List.filter_cons]
          simp [hat, hrec, Nat.add_assoc]
    rw [hadd π hnd ha, ih hS, List.length_cons]

private theorem serialPos_props {S : Schedule} {π : List ℕ} (hnd : π.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ π) {p : ℕ} (hp : p < S.length) :
    serialPos S π p < (serial S π).length ∧
    action (serial S π) (serialPos S π p) = action S p ∧
    stepIdx (serial S π) (serialPos S π p) = stepIdx S p := by
  have hat : (action S p).1 ∈ π := by
    apply hmem
    rw [action, List.getD_eq_getElem _ _ hp]
    exact List.getElem_mem hp
  have hsp := serial_split S hat
  have hpre := serial_length_prefix S π (action S p).1
  obtain ⟨hlt, hget⟩ := stepIdx_lt_and_getElem hp
  have hposlt : serialPos S π p < (serial S π).length := by
    rw [hsp, List.length_append, List.length_append, hpre, serialPos]
    omega
  have hact : action (serial S π) (serialPos S π p) = action S p := by
    rw [action, List.getD_eq_getElem?_getD, hsp, List.append_assoc,
      List.getElem?_append_right (by rw [hpre, serialPos]; omega), hpre, serialPos,
      Nat.add_sub_cancel_left, List.getElem?_append_left hlt, hget]
    rfl
  have hidx : stepIdx (serial S π) (serialPos S π p) = stepIdx S p := by
    unfold stepIdx
    rw [hact, hsp, List.append_assoc, serialPos, List.take_append,
      List.take_of_length_le (hpre ▸ Nat.le_add_right _ _), hpre, Nat.add_sub_cancel_left,
      List.take_append, Nat.sub_eq_zero_of_le hlt.le, List.take_zero, List.append_nil,
      List.filter_append]
    have hnot : (action S p).1 ∉ π.take (π.idxOf (action S p).1) := by
      intro hmem'
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem'
      rw [List.getElem_take] at hjeq
      rw [List.length_take, min_eq_left (List.idxOf_le_length)] at hj
      have hi : π.idxOf (action S p).1 < π.length := List.idxOf_lt_length_iff.mpr hat
      have hne := (List.nodup_iff_injective_getElem.mp hnd).ne (a₁ := ⟨j, hj.trans hi⟩)
        (a₂ := ⟨π.idxOf (action S p).1, hi⟩) (by simp; omega)
      exact hne (hjeq.trans (List.getElem_idxOf hi).symm)
    have hfil1 : (serial S (π.take (π.idxOf (action S p).1))).filter
        (fun a => a.1 == (action S p).1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro a ha
      simp only [serial, List.mem_flatMap, List.mem_filter, beq_iff_eq] at ha
      obtain ⟨u, hu, -, rfl⟩ := ha
      simp [show a.1 ≠ (action S p).1 from fun h => hnot (h ▸ hu)]
    have hfil2 : ((txnBlock S (action S p).1).take (stepIdx S p)).filter
        (fun a => a.1 == (action S p).1) = (txnBlock S (action S p).1).take (stepIdx S p) := by
      rw [List.filter_eq_self]
      intro a ha
      have ha' := List.mem_of_mem_take ha
      exact (List.mem_filter.mp ha').2
    rw [hfil1, hfil2, List.nil_append, List.length_take, min_eq_left hlt.le]
    rfl
  exact ⟨hposlt, hact, hidx⟩

private theorem blockOffset_add_le (S : Schedule) {π : List ℕ} {t₁ t₂ : ℕ}
    (h1 : t₁ ∈ π) (h2 : t₂ ∈ π) (hidx : π.idxOf t₁ < π.idxOf t₂) :
    blockOffset S π t₁ + (txnBlock S t₁).length ≤ blockOffset S π t₂ := by
  have hi1 : π.idxOf t₁ < π.length := List.idxOf_lt_length_iff.mpr h1
  have hi2 : π.idxOf t₂ < π.length := List.idxOf_lt_length_iff.mpr h2
  have hpre : π.take (π.idxOf t₂) =
      π.take (π.idxOf t₁) ++
        t₁ :: (π.drop (π.idxOf t₁ + 1)).take (π.idxOf t₂ - (π.idxOf t₁ + 1)) := by
    have h := List.take_append_drop (π.idxOf t₁ + 1) (π.take (π.idxOf t₂))
    rw [List.take_take, min_eq_left (by omega : π.idxOf t₁ + 1 ≤ π.idxOf t₂), List.drop_take] at h
    rw [← h, List.take_succ_eq_append_getElem hi1, List.getElem_idxOf hi1, List.append_assoc,
      List.singleton_append]
  unfold blockOffset
  rw [hpre, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

private theorem serialPos_lt_iff {S : Schedule} {π : List ℕ}
    (hmem : ∀ a ∈ S, a.1 ∈ π) {q p : ℕ} (hq : q < S.length) (hp : p < S.length) :
    serialPos S π q < serialPos S π p ↔
      π.idxOf (action S q).1 < π.idxOf (action S p).1 ∨
        ((action S q).1 = (action S p).1 ∧ q < p) := by
  have hqt : (action S q).1 ∈ π :=
    hmem _ (by rw [action, List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)
  have hpt : (action S p).1 ∈ π :=
    hmem _ (by rw [action, List.getD_eq_getElem _ _ hp]; exact List.getElem_mem hp)
  have hqlt := (stepIdx_lt_and_getElem hq).1
  have hplt := (stepIdx_lt_and_getElem hp).1
  rcases lt_trichotomy (π.idxOf (action S q).1) (π.idxOf (action S p).1) with hlt | heq | hgt
  · have hle := blockOffset_add_le S hqt hpt hlt
    have hsp : serialPos S π q < serialPos S π p := by unfold serialPos; omega
    simp [hsp, hlt]
  · have hteq : (action S q).1 = (action S p).1 := (List.idxOf_inj hqt).mp heq
    have hiff : stepIdx S q < stepIdx S p ↔ q < p := by
      rcases lt_trichotomy q p with h | rfl | h
      · simp [h, stepIdx_strictMono h hp hteq]
      · simp
      · have h' := stepIdx_strictMono h hq hteq.symm
        constructor <;> intro <;> omega
    simp only [serialPos, hteq, Nat.add_lt_add_iff_left, hiff, lt_irrefl, false_or, true_and]
  · have hle := blockOffset_add_le S hpt hqt hgt
    have hsp : serialPos S π p < serialPos S π q := by unfold serialPos; omega
    have hne : (action S q).1 ≠ (action S p).1 := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
    constructor <;> intro h
    · omega
    · rcases h with h' | ⟨h', -⟩
      · omega
      · exact absurd h' hne

private theorem serialPos_surj {S : Schedule} {π : List ℕ} (hnd : π.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ π) {p' : ℕ} (hp' : p' < (serial S π).length) :
    ∃ p < S.length, serialPos S π p = p' := by
  have hlen := serial_length_eq hnd hmem
  let f : Fin S.length → Fin S.length := fun i =>
    ⟨serialPos S π i.1, (serialPos_props hnd hmem i.2).1.trans_eq hlen⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : serialPos S π i.1 = serialPos S π j.1 := congrArg Fin.val hij
    apply Fin.ext
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · by_cases ht : (action S i.1).1 = (action S j.1).1
      · have := (serialPos_lt_iff hmem i.2 j.2).mpr (Or.inr ⟨ht, hlt⟩); omega
      · rcases lt_trichotomy (π.idxOf (action S i.1).1) (π.idxOf (action S j.1).1) with h | h | h
        · have := (serialPos_lt_iff hmem i.2 j.2).mpr (Or.inl h); omega
        · have hi : (action S i.1).1 ∈ π :=
            hmem _ (by rw [action, List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem i.2)
          exact absurd ((List.idxOf_inj hi).mp h) ht
        · have := (serialPos_lt_iff hmem j.2 i.2).mpr (Or.inl h); omega
    · exact heq
    · by_cases ht : (action S j.1).1 = (action S i.1).1
      · have := (serialPos_lt_iff hmem j.2 i.2).mpr (Or.inr ⟨ht, hgt⟩); omega
      · rcases lt_trichotomy (π.idxOf (action S j.1).1) (π.idxOf (action S i.1).1) with h | h | h
        · have := (serialPos_lt_iff hmem j.2 i.2).mpr (Or.inl h); omega
        · have hj : (action S j.1).1 ∈ π :=
            hmem _ (by rw [action, List.getD_eq_getElem _ _ j.2]; exact List.getElem_mem j.2)
          exact absurd ((List.idxOf_inj hj).mp h) ht
        · have := (serialPos_lt_iff hmem i.2 j.2).mpr (Or.inl h); omega
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨p', hp'.trans_eq hlen⟩
  exact ⟨i.1, i.2, congrArg Fin.val hi⟩

private theorem reads_before_serialPos {S : Schedule} {π : List ℕ} (hnd : π.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ π) {p : ℕ} (hp : p < S.length) :
    ((List.range (serialPos S π p)).filter fun q' =>
        (action (serial S π) q').1 == (action S p).1 && !(action (serial S π) q').2.2) =
      (((List.range p).filter fun q =>
        (action S q).1 == (action S p).1 && !(action S q).2.2)).map (serialPos S π) := by
  have h1 : (((List.range (serialPos S π p)).filter fun q' =>
      (action (serial S π) q').1 == (action S p).1 && !(action (serial S π) q').2.2)).Pairwise
      (· < ·) := List.pairwise_lt_range.filter _
  have h2 : ((((List.range p).filter fun q =>
      (action S q).1 == (action S p).1 && !(action S q).2.2)).map (serialPos S π)).Pairwise
      (· < ·) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp_of_mem ?_
    intro q₁ q₂ hq₁ hq₂ hlt
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hq₁ hq₂
    exact (serialPos_lt_iff hmem (hq₁.1.trans hp) (hq₂.1.trans hp)).mpr
      (Or.inr ⟨hq₁.2.1.trans hq₂.2.1.symm, hlt⟩)
  have hperm : (((List.range (serialPos S π p)).filter fun q' =>
      (action (serial S π) q').1 == (action S p).1 && !(action (serial S π) q').2.2)).Perm
      ((((List.range p).filter fun q =>
        (action S q).1 == (action S p).1 && !(action S q).2.2)).map (serialPos S π)) := by
    refine (List.perm_ext_iff_of_nodup h1.nodup h2.nodup).mpr fun q' => ?_
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      List.mem_map]
    constructor
    · rintro ⟨hq'lt, hqt, hqw⟩
      have hq'len : q' < (serial S π).length := hq'lt.trans (serialPos_props hnd hmem hp).1
      obtain ⟨q, hq, rfl⟩ := serialPos_surj hnd hmem hq'len
      have hact := (serialPos_props hnd hmem hq).2.1
      rw [hact] at hqt hqw
      have hqp : q < p := by
        rcases (serialPos_lt_iff hmem hq hp).mp hq'lt with hidx | ⟨-, hlt⟩
        · rw [hqt] at hidx; exact absurd hidx (lt_irrefl _)
        · exact hlt
      exact ⟨q, ⟨hqp, hqt, hqw⟩, rfl⟩
    · rintro ⟨q, ⟨hqp, hqt, hqw⟩, rfl⟩
      have hq := hqp.trans hp
      have hact := (serialPos_props hnd hmem hq).2.1
      exact ⟨(serialPos_lt_iff hmem hq hp).mpr (Or.inr ⟨hqt, hqp⟩), hact ▸ hqt, hact ▸ hqw⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ hlt hgt => absurd (hlt.trans hgt) (lt_irrefl _)) h1 h2

private theorem all_reads_serialPos {S : Schedule} {π : List ℕ} (hnd : π.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ π) (t : ℕ) :
    ((List.range (serial S π).length).filter fun q' =>
        (action (serial S π) q').1 == t && !(action (serial S π) q').2.2) =
      (((List.range S.length).filter fun q =>
        (action S q).1 == t && !(action S q).2.2)).map (serialPos S π) := by
  have h1 : (((List.range (serial S π).length).filter fun q' =>
      (action (serial S π) q').1 == t && !(action (serial S π) q').2.2)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have h2 : ((((List.range S.length).filter fun q =>
      (action S q).1 == t && !(action S q).2.2)).map (serialPos S π)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range.filter _).imp_of_mem ?_
    intro q₁ q₂ hq₁ hq₂ hlt
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hq₁ hq₂
    exact (serialPos_lt_iff hmem hq₁.1 hq₂.1).mpr (Or.inr ⟨hq₁.2.1.trans hq₂.2.1.symm, hlt⟩)
  have hperm : (((List.range (serial S π).length).filter fun q' =>
      (action (serial S π) q').1 == t && !(action (serial S π) q').2.2)).Perm
      ((((List.range S.length).filter fun q =>
        (action S q).1 == t && !(action S q).2.2)).map (serialPos S π)) := by
    refine (List.perm_ext_iff_of_nodup h1.nodup h2.nodup).mpr fun q' => ?_
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      List.mem_map]
    constructor
    · rintro ⟨hq'len, hqt, hqw⟩
      obtain ⟨q, hq, rfl⟩ := serialPos_surj hnd hmem hq'len
      have hact := (serialPos_props hnd hmem hq).2.1
      rw [hact] at hqt hqw
      exact ⟨q, ⟨hq, hqt, hqw⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hqt, hqw⟩, rfl⟩
      have hpr := serialPos_props hnd hmem hq
      exact ⟨hpr.1, hpr.2.1 ▸ hqt, hpr.2.1 ▸ hqw⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ hlt hgt => absurd (hlt.trans hgt) (lt_irrefl _)) h1 h2

/-! ### Last writes -/

-- Whether position `q` of `S` holds a write of variable `x`.
private def writesAt (S : Schedule) (x q : ℕ) : Bool :=
  (action S q).2.2 && (action S q).2.1 == x

-- The last write of variable `x` among the first `N` positions of `S`.
private def lastWrite (S : Schedule) (x N : ℕ) : Option ℕ :=
  ((List.range N).filter (writesAt S x)).getLast?

-- Compares positions of `S` by the place of the transaction in `L`, then by the position in `S`. If
-- `L` contains every transaction acting in `S`, this is their order in `serial S L` (`before_iff`).
private def before (S : Schedule) (L : List ℕ) (q p : ℕ) : Bool :=
  decide (L.idxOf (action S q).1 < L.idxOf (action S p).1) ||
    (decide ((action S q).1 = (action S p).1) && decide (q < p))

-- Whether `q` is the last write of variable `x`, in the order `lt`, among the positions of `S` that
-- satisfy `inside`.
private def isLast (S : Schedule) (lt : ℕ → ℕ → Bool) (inside : ℕ → Bool) (x q : ℕ) : Bool :=
  writesAt S x q && inside q &&
    (List.range S.length).all fun r => !(lt q r && inside r && writesAt S x r)

-- Let `σ` send the positions of `S` to positions of `T` so that it preserves the writes of `x`,
-- turns the order `lt` into `<`, and reaches each of the first `N` positions of `T`, and let
-- `inside` hold for the positions that `σ` sends to one of these. Then `σ q` is the last write of
-- `x` among the first `N` positions of `T` if and only if `q` passes the test `isLast`.
private theorem lastWrite_eq_some_iff {S T : Schedule} {σ : ℕ → ℕ} {lt : ℕ → ℕ → Bool}
    {inside : ℕ → Bool} {x N : ℕ} (hw : ∀ q < S.length, writesAt T x (σ q) = writesAt S x q)
    (hsurj : ∀ q' < N, ∃ q < S.length, σ q = q')
    (hlt : ∀ q < S.length, ∀ r < S.length, lt q r = true ↔ σ q < σ r)
    (hin : ∀ q < S.length, inside q = true ↔ σ q < N) {q : ℕ} (hq : q < S.length) :
    lastWrite T x N = some (σ q) ↔ isLast S lt inside x q = true := by
  simp only [lastWrite, filter_range_getLast?_some, isLast, Bool.and_eq_true, hw q hq, hin q hq,
    List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨⟨h₂, h₁⟩, fun r hr => Bool.eq_false_iff.2 fun h => ?_⟩
    simp only [Bool.and_eq_true, hlt q hq r hr, hin r hr] at h
    have := h₃ _ h.1.1 h.1.2
    rw [hw r hr, h.2] at this
    cases this
  · rintro ⟨⟨h₂, h₁⟩, h₃⟩
    refine ⟨h₁, h₂, fun q' hqq' hq' => ?_⟩
    obtain ⟨r, hr, rfl⟩ := hsurj q' hq'
    have := h₃ r hr
    rw [(hlt q hq r hr).2 hqq', (hin r hr).2 hq'] at this
    rw [hw r hr]
    simpa using this

private theorem before_iff {S : Schedule} {L : List ℕ} (hmem : ∀ a ∈ S, a.1 ∈ L) {q p : ℕ}
    (hq : q < S.length) (hp : p < S.length) :
    before S L q p = true ↔ serialPos S L q < serialPos S L p := by
  simp [before, serialPos_lt_iff hmem hq hp]

private theorem serialPos_inj {S : Schedule} {L : List ℕ} (hmem : ∀ a ∈ S, a.1 ∈ L) {q p : ℕ}
    (hq : q < S.length) (hp : p < S.length) (h : serialPos S L q = serialPos S L p) : q = p := by
  have h₁ := (serialPos_lt_iff hmem hq hp).not.1 h.not_lt
  have h₂ := (serialPos_lt_iff hmem hp hq).not.1 h.not_gt
  have ht : (action S q).1 = (action S p).1 :=
    (List.idxOf_inj (hmem _ (by
      rw [action, List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq))).1 (by omega)
  simp only [ht, true_and] at h₁ h₂
  omega

-- Let `L` have no repetition and contain every transaction acting in `S`, and let `inside` and
-- `inside'` describe the first `N` positions of `S` and the first `N'` positions of `serial S L`,
-- for `N` and `N'` at most the lengths of these schedules. The last writes of `x` in the two
-- segments are the same action if and only if the tests `isLast` for the two orders agree on every
-- position.
private theorem lastWrite_serial_iff {S : Schedule} {L : List ℕ} (hnd : L.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ L) {N N' : ℕ} {inside inside' : ℕ → Bool} (hN : N ≤ S.length)
    (hN' : N' ≤ (serial S L).length) (hin : ∀ q < S.length, inside q = true ↔ q < N)
    (hin' : ∀ q < S.length, inside' q = true ↔ serialPos S L q < N') (x : ℕ) :
    lastWrite (serial S L) x N' = (lastWrite S x N).map (serialPos S L) ↔
      ∀ q < S.length, isLast S (fun q r => decide (q < r)) inside x q =
        isLast S (before S L) inside' x q := by
  have h₁ {q : ℕ} (hq : q < S.length) : lastWrite S x N = some q ↔
      isLast S (fun q r => decide (q < r)) inside x q = true :=
    lastWrite_eq_some_iff (T := S) (σ := id) (x := x) (fun _ _ => rfl)
      (fun q hq => ⟨q, hq.trans_le hN, rfl⟩) (fun _ _ _ _ => decide_eq_true_iff) hin hq
  have h₂ {q : ℕ} (hq : q < S.length) : lastWrite (serial S L) x N' = some (serialPos S L q) ↔
      isLast S (before S L) inside' x q = true :=
    lastWrite_eq_some_iff (T := serial S L) (x := x)
      (fun q hq => by simp only [writesAt, (serialPos_props hnd hmem hq).2.1])
      (fun q' hq' => serialPos_surj hnd hmem (hq'.trans_le hN'))
      (fun _ hq _ hr => before_iff hmem hq hr) hin' hq
  constructor
  · intro h q hq
    rw [Bool.eq_iff_iff, ← h₁ hq, ← h₂ hq, h]
    cases hl : lastWrite S x N with
    | none => simp
    | some r =>
      have hr := (filter_range_getLast?_some.1 hl).1.trans_le hN
      simpa using ⟨congrArg _, serialPos_inj hmem hr hq⟩
  · intro h
    cases hl : lastWrite S x N with
    | some q =>
      have hq := (filter_range_getLast?_some.1 hl).1.trans_le hN
      exact (h₂ hq).2 (h q hq ▸ (h₁ hq).1 hl)
    | none =>
      cases hl' : lastWrite (serial S L) x N' with
      | none => rfl
      | some q' =>
        obtain ⟨q, hq, rfl⟩ := serialPos_surj hnd hmem
          ((filter_range_getLast?_some.1 hl').1.trans_le hN')
        have := (h₁ hq).2 (h q hq ▸ (h₂ hq).1 hl')
        rw [hl] at this
        cases this

/-! ### Agreement of a schedule with a serial schedule -/

-- The value of variable `x` after the write at the given position of `S`, or its original value.
private def valueFrom (S : Schedule) (x : ℕ) : Option ℕ → Value
  | none => .init x
  | some q => valAt S q

private theorem finalValue_eq (S : Schedule) (x : ℕ) :
    finalValue S (standard S) x = valueFrom S x (lastWrite S x S.length) := by
  change (match lastWrite S x S.length with
    | none => Value.init x
    | some q => (values S (standard S)).getD q (.init x)) = _
  cases h : lastWrite S x S.length with
  | none => rfl
  | some q =>
    have hq : q < (values S (standard S)).length := by
      rw [values_length]
      exact (filter_range_getLast?_some.1 h).1
    simp only [valueFrom, valAt, List.getD_eq_getElem _ _ hq]

private theorem valAt_read_eq {S : Schedule} {p : ℕ} (hp : p < S.length)
    (hr : (action S p).2.2 = false) :
    valAt S p = valueFrom S (action S p).2.1 (lastWrite S (action S p).2.1 p) := by
  rw [valAt_read hp hr]
  change _ = valueFrom S _ (standard S p)
  cases standard S p <;> rfl

-- Let `L` have no repetition and contain every transaction acting in `S`, and let `N` and `N'` be
-- at most the lengths of `S` and `serial S L`. If `x` has the same symbolic value after the first
-- `N` steps of `S` as after the first `N'` steps of `serial S L`, then its last writes there are
-- the same action.
private theorem lastWrite_eq_of_valueFrom_eq {S : Schedule} {L : List ℕ} (hnd : L.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ L) {x N N' : ℕ} (hN : N ≤ S.length) (hN' : N' ≤ (serial S L).length)
    (h : valueFrom S x (lastWrite S x N) = valueFrom (serial S L) x (lastWrite (serial S L) x N')) :
    lastWrite (serial S L) x N' = (lastWrite S x N).map (serialPos S L) := by
  cases hl : lastWrite S x N with
  | none =>
    cases hl' : lastWrite (serial S L) x N' with
    | none => rfl
    | some q' =>
      obtain ⟨hq', hw', -⟩ := filter_range_getLast?_some.1 hl'
      rw [hl, hl', valueFrom, valueFrom,
        valAt_write (hq'.trans_le hN') (Bool.and_eq_true_iff.1 hw').1] at h
      cases h
  | some q =>
    obtain ⟨hq, hw, -⟩ := filter_range_getLast?_some.1 hl
    have hq := hq.trans_le hN
    have hw := (Bool.and_eq_true_iff.1 hw).1
    cases hl' : lastWrite (serial S L) x N' with
    | none =>
      rw [hl, hl', valueFrom, valueFrom, valAt_write hq hw] at h
      cases h
    | some q' =>
      obtain ⟨hq', hw', -⟩ := filter_range_getLast?_some.1 hl'
      obtain ⟨r, hr, rfl⟩ := serialPos_surj hnd hmem (hq'.trans_le hN')
      have hpr := serialPos_props hnd hmem hr
      rw [hl, hl', valueFrom, valueFrom, valAt_write hq hw,
        valAt_write hpr.1 (Bool.and_eq_true_iff.1 hw').1, hpr.2.1, hpr.2.2] at h
      obtain ⟨ht, hk, -⟩ := Value.app.inj h
      have : q = r := by
        rcases lt_trichotomy q r with h | h | h
        · exact absurd (stepIdx_strictMono h hr ht) (by omega)
        · exact h
        · exact absurd (stepIdx_strictMono h hq ht.symm) (by omega)
      rw [this, Option.map_some]

-- Matching reads-from sources implies equal symbolic values at every position.
private theorem valAt_eq_of_standard {S : Schedule} {π : List ℕ} (hnd : π.Nodup)
    (hmem : ∀ a ∈ S, a.1 ∈ π)
    (hstd : ∀ p, p < S.length → (action S p).2.2 = false →
      standard (serial S π) (serialPos S π p) = (standard S p).map (serialPos S π))
    (p : ℕ) (hp : p < S.length) : valAt S p = valAt (serial S π) (serialPos S π p) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    have hpr := serialPos_props hnd hmem hp
    cases hw : (action S p).2.2 with
    | false =>
      rw [valAt_read hp hw, valAt_read hpr.1 (hpr.2.1 ▸ hw), hpr.2.1, hstd p hp hw]
      cases hq : standard S p with
      | none => rfl
      | some q =>
        have hqp : q < p := (filter_range_getLast?_some.mp hq).1
        exact ih q hqp (hqp.trans hp)
    | true =>
      rw [valAt_write hp hw, valAt_write hpr.1 (hpr.2.1 ▸ hw), hpr.2.1, hpr.2.2,
        reads_before_serialPos hnd hmem hp, List.map_map]
      congr 1
      apply List.map_congr_left
      intro q hq
      have hqp : q < p := List.mem_range.mp (List.mem_filter.mp hq).1
      exact ih q hqp (hqp.trans hp)

-- Whether every read of `S` has the same source in the order of `S` as in the order `before S L`,
-- and the variable of every action of `S` has the same final write in both orders.
private def agree (S : Schedule) (L : List ℕ) : Bool :=
  (List.range S.length).all fun p => (List.range S.length).all fun q =>
    ((action S p).2.2 ||
      decide (isLast S (fun q r => decide (q < r)) (fun q => decide (q < p)) (action S p).2.1 q =
        isLast S (before S L) (fun q => before S L q p) (action S p).2.1 q)) &&
    decide (isLast S (fun q r => decide (q < r)) (fun _ => true) (action S p).2.1 q =
      isLast S (before S L) (fun _ => true) (action S p).2.1 q)

-- For a list `L` without repetition that contains every transaction acting in `S`, the test `agree`
-- decides whether `S` and `serial S L` agree on all final values and on all reads.
private theorem agree_iff {S : Schedule} {L : List ℕ} (hnd : L.Nodup) (hmem : ∀ a ∈ S, a.1 ∈ L) :
    agree S L = true ↔
      (∀ x, finalValue S (standard S) x = finalValue (serial S L) (standard (serial S L)) x) ∧
        ∀ t, readValues S t = readValues (serial S L) t := by
  have hprops {p : ℕ} (hp : p < S.length) := serialPos_props hnd hmem hp
  have hread {p : ℕ} (hp : p < S.length) :=
    lastWrite_serial_iff hnd hmem hp.le (hprops hp).1.le (fun _ _ => decide_eq_true_iff)
      (fun _ hq => before_iff hmem hq hp) (action S p).2.1
  have hfin := lastWrite_serial_iff hnd hmem le_rfl le_rfl (inside := fun _ => true)
    (inside' := fun _ => true) (fun q hq => by simp [hq]) fun q hq => by simp [(hprops hq).1]
  simp only [agree, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · intro h
    have hval := valAt_eq_of_standard hnd hmem fun p hp hr => by
      change lastWrite (serial S L) (action (serial S L) (serialPos S L p)).2.1 _ = _
      rw [(hprops hp).2.1]
      exact (hread hp).2 fun q hq => (h p hp q hq).1.resolve_left (by simp [hr])
    refine ⟨fun x => ?_, fun t => ?_⟩
    · have hx := (hfin x).2 fun q hq => by
        by_cases hw : writesAt S x q = true
        · have hx : (action S q).2.1 = x := beq_iff_eq.1 (Bool.and_eq_true_iff.1 hw).2
          exact hx ▸ (h q hq q hq).2
        · simp [isLast, hw]
      rw [finalValue_eq, finalValue_eq, hx]
      cases hl : lastWrite S x S.length with
      | none => rfl
      | some q => exact hval q (filter_range_getLast?_some.1 hl).1
    · simp only [readValues]
      rw [all_reads_serialPos hnd hmem t, List.map_map]
      exact List.map_congr_left fun p hp => hval p (List.mem_range.1 (List.mem_filter.1 hp).1)
  · rintro ⟨hf, hr⟩ p hp q hq
    refine ⟨?_, (hfin _).1 (lastWrite_eq_of_valueFrom_eq hnd hmem le_rfl le_rfl ?_) q hq⟩
    · cases hw : (action S p).2.2 with
      | true => exact Or.inl rfl
      | false =>
        have hv : valAt S p = valAt (serial S L) (serialPos S L p) := by
          have h := hr (action S p).1
          simp only [readValues] at h
          rw [all_reads_serialPos hnd hmem, List.map_map] at h
          exact List.map_inj_left.1 h p (List.mem_filter.2 ⟨List.mem_range.2 hp, by simp [hw]⟩)
        rw [valAt_read_eq hp hw, valAt_read_eq (hprops hp).1 ((hprops hp).2.1 ▸ hw),
          (hprops hp).2.1] at hv
        exact Or.inr ((hread hp).1
          (lastWrite_eq_of_valueFrom_eq hnd hmem hp.le (hprops hp).1.le hv) q hq)
    · rw [← finalValue_eq, ← finalValue_eq]
      exact hf _

/-! ### The check on decoded values -/

-- The check of a list `L` of transactions against an instance `(n, S)`.
private def check (c : MultiversionSerializabilityInstance × List ℕ) : Bool :=
  decide (c.2.dedup = c.2) && c.2.all (fun t => decide (t < c.1.1)) &&
    c.1.2.all (fun a => decide (a.1 ∈ c.2)) && agree c.1.2 c.2

private theorem check_iff {n : ℕ} {S : Schedule} {L : List ℕ} : check ((n, S), L) = true ↔
    L.Nodup ∧ (∀ t ∈ L, t < n) ∧ (∀ a ∈ S, a.1 ∈ L) ∧ agree S L = true := by
  simp [check, List.dedup_eq_self, and_assoc]

-- An instance with a certificate that passes the check is well formed and view serializable: append
-- the missing transactions to the list.
private theorem check_sound {i : MultiversionSerializabilityInstance} {L : List ℕ}
    (h : check (i, L) = true) : WellFormed i ∧ ViewSerializabilityFeasible i := by
  obtain ⟨n, S⟩ := i
  obtain ⟨hnd, hlt, hmem, ha⟩ := check_iff.1 h
  have hs : serial S (L ++ (List.range n).filter (· ∉ L)) = serial S L := by
    simp only [serial, List.flatMap_append, List.append_right_eq_self, List.flatMap_eq_nil_iff,
      List.mem_filter, List.filter_eq_nil_iff, decide_eq_true_eq, beq_iff_eq]
    exact fun t ht a haS hat => ht.2 (hat ▸ hmem a haS)
  refine ⟨fun a haS => hlt _ (hmem a haS), L ++ (List.range n).filter (· ∉ L), ?_, ?_⟩
  · refine (List.perm_ext_iff_of_nodup (List.nodup_append.2 ⟨hnd, List.nodup_range.filter _,
      fun t ht u hu htu => ?_⟩) List.nodup_range).2 fun t => ?_
    · simp [← htu, ht] at hu
    · by_cases ht : t ∈ L <;> simp [ht, hlt]
  · rw [hs]
    exact (agree_iff hnd hmem).1 ha

-- A well-formed view-serializable instance has a certificate that passes the check and lists only
-- transactions acting in the schedule: keep these from the serial order. Its encoding has at most
-- `ℓ (2 ℓ + 1)` bits, where `ℓ` is the length of the encoding of the instance.
private theorem check_complete {i : MultiversionSerializabilityInstance}
    (hwf : WellFormed i) (hfeas : ViewSerializabilityFeasible i) :
    ∃ L : List ℕ, check (i, L) = true ∧
      (bitEncode L).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨n, S⟩ := i
  obtain ⟨π, hπ, hv⟩ := hfeas
  let L := π.filter fun t => decide (t ∈ S.map Prod.fst)
  have hnd : L.Nodup := (hπ.nodup_iff.2 List.nodup_range).filter _
  have hsub : L ⊆ S.map Prod.fst := fun t ht => of_decide_eq_true (List.mem_filter.1 ht).2
  have hmem : ∀ a ∈ S, a.1 ∈ L := fun a ha => List.mem_filter.2
    ⟨hπ.mem_iff.2 (List.mem_range.2 (hwf a ha)), decide_eq_true (List.mem_map_of_mem ha)⟩
  have hs : serial S L = serial S π := by
    simp only [L, serial]
    clear * -
    induction π with
    | nil => rfl
    | cons t π ih =>
      by_cases ht : t ∈ S.map Prod.fst
      · rw [List.filter_cons_of_pos (by simpa using ht), List.flatMap_cons, ih, List.flatMap_cons]
      · rw [List.filter_cons_of_neg (by simpa using ht), ih, List.flatMap_cons,
          List.filter_eq_nil_iff.2 fun a ha hat => ht (List.mem_map.2 ⟨a, ha, by simpa using hat⟩),
          List.nil_append]
  refine ⟨L, check_iff.2 ⟨hnd, fun t ht => List.mem_range.1 (hπ.subset (List.mem_of_mem_filter ht)),
    hmem, (agree_iff hnd hmem).2 (hs ▸ hv)⟩, ?_⟩
  have hS := PolyRaw.length_encode_snd_le (n, S)
  refine (PolyRaw.length_encode_list_le L (bitEncode (n, S)).length fun t ht => ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (hsub ht)
    exact ((PolyRaw.length_encode_fst_le a).trans (PolyRaw.length_encode_mem_le ha)).trans hS
  · calc L.length ≤ (S.map Prod.fst).length := (List.subperm_of_subset hnd hsub).length_le
      _ = S.length := List.length_map _
      _ ≤ _ := (PolyRaw.length_le_encode_list S).trans hS

private theorem polyRaw_check : PolyRaw check := by
  unfold check
  simp only [agree, isLast, before, writesAt, action, beq_eq_decide]
  fun_prop

/-! ### Membership in NP -/

/-- **VIEW SERIALIZABILITY belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem viewSerializability_mem_NP :
    viewSerializabilityDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod hn (polyCanonical_list (polyCanonical_prod hn
      (polyCanonical_prod hn polyCanonical_bool))))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn
      (polyDecodable_prod dn polyDecodable_bool))))
    (polyCanonical_list hn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ ViewSerializabilityFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ => check_sound) (Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := MultiversionSerializabilityInstance) x <;>
      simp [viewSerializabilityDec, h]
  · simpa using check_complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.ViewSerializability
