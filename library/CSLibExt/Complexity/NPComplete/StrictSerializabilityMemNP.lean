/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StrictSerializabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolyTimeKit.RawFrames
import Mathlib.Data.List.ProdSigma

/-!
# Strict serializability belongs to NP

The certificate gives a transaction order and a relation between writes of the two schedules.
Related writes must use the same function symbol and have pairwise matching inputs. It suffices
to relate the last writes and close under the reads on which they depend: comparing every read
would be too strong. The verifier never builds a tree of symbolic values.

`Reads` and `Checks` lift the frame operations to decoded lists. Flat maps compute `flatten`
and `serial`. `matches_sound` follows links backwards in the original schedule;
`matches_complete` takes all pairs of writes having equal values. `Pass` checks the transaction
order on the original steps, so even a step on no variables counts. `cert_length` bounds the
order and the links in terms of the raw input length, using the presence of every transaction
to bound the binary transaction count. The shared verifier rejects decoding failures on either tape.
-/

namespace MetaMathlibExt.Complexity.NPComplete.StrictSerializability

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests
open MultipleDepotVehicleScheduling (Calc)
open MetaMathlibExt.Complexity.NPComplete.MultiversionSerializability
  (Schedule action standard finalValue serial values Value stepValue)

private abbrev Word := List Bool

/-! ### Polynomial-time operations on decoded data

A program may return any representation that decodes correctly. In particular, projections need
not normalise the binary numerals on the input tape. -/

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]

private theorem checksBit {f : A → Bool} (hf : Reads f) : Checks fun a => f a = true := by
  obtain ⟨_, hp, h⟩ := hf
  refine ⟨_, polyHead hp, fun e => ?_⟩
  rw [bool_eq_of_decode (h e)]
  rfl

-- Enumerate one binary index per complete frame of the actual input list.
private theorem readsIndices {l : A → List B} (hl : Reads l) :
    Reads fun a => List.range (l a).length := by
  obtain ⟨g, hg, he⟩ := hl
  have ht := polyFlatMapRange (n := fun s => frameCount (g s))
    (f := fun _ i => delimit (bitEncode i)) (hg.comp polyUnaryFrameCount)
    ((polyFirstFrame.comp polyLengthBinary).comp polyDelimit)
  refine ⟨_, ht, ?_⟩
  intro s a e
  obtain ⟨bs, h, hf⟩ := MaximumWeightConnectedSubgraph.frames_of_decode (he e)
  rw [h, frameCount_frames, hf.length_eq,
    ← Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, bitDecode_bitEncode]

private theorem readsLastIndex {l : A → List ℕ} (hl : Reads l) :
    Reads fun a => (l a).tail.length := by
  obtain ⟨g, hg, he⟩ := hl
  refine ⟨_, ((hg.comp polyAfterFrame).comp polyUnaryFrameCount).comp polyLengthBinary, ?_⟩
  intro s a e
  obtain ⟨bs, h, hf⟩ := MaximumWeightConnectedSubgraph.frames_of_decode (he e)
  have hlen : frameCount (afterFrame (g s)) = (l a).tail.length := by
    rw [h, List.length_tail, ← hf.length_eq]
    cases bs with
    | nil => simpa using frameCount_frames []
    | cons p ps => simp
  simp only [Function.comp_apply, List.length_replicate, hlen]
  exact bitDecode_bitEncode _

private theorem readsFilter {l : A → List B} {f : A → B → Bool} (hl : Reads l)
    (hf : Checks fun z : A × B => f z.1 z.2 = true) : Reads fun a => (l a).filter (f a) := by
  have he (a : A) (bs : List B) : bs.filter (f a) =
      bs.flatMap fun b => if f a b then [b] else [] := by
    induction bs with
    | nil => rfl
    | cons b bs ih => cases hh : f a b <;> simp [hh, ih]
  simp only [he]
  apply Calc.flatMap hl (g := fun a b => if f a b then [b] else [])
  exact MultipleDepotVehicleScheduling.Test.branch hf (Calc.single Reads.self.snd) (Reads.const [])

private theorem readsInitial {l : A → List B} {j : A → ℕ} (hl : Reads l)
    (hj : Reads j) : Reads fun a => List.range (min (j a) (l a).length) := by
  have he (n p : ℕ) : List.range (min p n) = (List.range n).filter (fun i => decide (i < p)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, ← ih]
      by_cases hn : n < p
      · rw [min_eq_right hn, min_eq_right hn.le, List.range_succ]; simp [hn]
      · rw [min_eq_left (by omega), min_eq_left (by omega)]; simp [hn]
  simp only [he]
  apply readsFilter (readsIndices hl) (f := fun a i => decide (i < j a))
  simp only [decide_eq_true_eq]
  exact Checks.lt Reads.self.snd hj.lift

private theorem readsTake {l : A → List B} {j : A → ℕ} (hl : Reads l)
    (hj : Reads j) (b : B) : Reads fun a => (l a).take (j a) := by
  have he (bs : List B) (i : ℕ) : bs.take i =
      (List.range (min i bs.length)).map fun k => bs.getD k b := by
    apply List.ext_getElem
    · simp
    intro k hk hk'
    simp only [List.length_take] at hk
    rw [List.getElem_take, List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _
      (lt_min_iff.mp hk).2]
  simp only [he]
  exact Calc.map (readsInitial hl hj) (g := fun a k => (l a).getD k b)
    (Calc.getD hl.lift Reads.self.snd b)

private theorem checksNodup {l : A → List ℕ} (hl : Reads l) : Checks fun a => (l a).Nodup := by
  obtain ⟨_, hg, he⟩ := hl
  exact ⟨_, BanksWinner.polyNodupNat hg, fun e => by simp [he e]⟩

/-! ### The dependency graph of the final values -/

private abbrev Links := List (ℕ × ℕ)

private def writes (S : Schedule) (p x : ℕ) : List ℕ :=
  (List.range (min p S.length)).filter fun q => (action S q).2.2 && (action S q).2.1 == x

private def reads (S : Schedule) (p : ℕ) : List ℕ :=
  (List.range (min p S.length)).filter fun q =>
    (action S q).1 == (action S p).1 && !(action S q).2.2

private def rankIn (S : Schedule) (p : ℕ) : ℕ :=
  ((S.take p).filter fun a => a.1 == (action S p).1).length

private def valAt (S : Schedule) (p : ℕ) : Value := (values S (standard S)).getD p (.init 0)

private def lookup (S : Schedule) (p x : ℕ) : Value :=
  match (writes S p x).getLast? with
  | none => .init x
  | some q => valAt S q

private def inputs (S : Schedule) (p : ℕ) : List Value :=
  (reads S p).map fun r => lookup S r (action S r).2.1

private theorem source_info {S : Schedule} {p x q : ℕ} (h : (writes S p x).getLast? = some q) :
    q < p ∧ q < S.length ∧ (action S q).2.2 = true := by
  have hm : q ∈ writes S p x := by obtain ⟨l, e⟩ := List.getLast?_eq_some_iff.mp h; simp [e]
  simp only [writes, List.mem_filter, List.mem_range, lt_min_iff, Bool.and_eq_true] at hm
  exact ⟨hm.1.1, hm.1.2, hm.2.1⟩

private theorem read_info {S : Schedule} {p r : ℕ} (h : r ∈ reads S p) :
    r < p ∧ r < S.length ∧ (action S r).2.2 = false := by
  simp only [reads, List.mem_filter, List.mem_range, lt_min_iff, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2.2⟩

-- A run only appends values, never overwriting an earlier one.
private theorem run_suffix (S L : Schedule) (v : List Value) :
    ∃ u, L.foldl (fun vs a => vs ++ [stepValue S (standard S) vs a]) v = v ++ u ∧
      u.length = L.length := by
  induction L generalizing v with
  | nil => exact ⟨[], by simp⟩
  | cons a L ih =>
    obtain ⟨u, hu, h⟩ := ih (v ++ [stepValue S (standard S) v a])
    exact ⟨_ :: u, by rw [List.foldl_cons, hu, List.append_assoc]; rfl, by simp [h]⟩

private theorem get_prefix (v w : List Value) (d e : Value) {p : ℕ} (hp : p < v.length) :
    (v ++ w).getD p d = v.getD p e := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hp, List.getElem?_eq_getElem hp,
    List.getD_eq_getElem _ _ hp]
  rfl

private theorem val_step {S : Schedule} {p : ℕ} (hp : p < S.length) :
    ∃ v, v.length = p ∧ valAt S p = stepValue S (standard S) v (action S p) ∧
      ∀ q < p, ∀ d, v.getD q d = valAt S q := by
  let F := fun v a => v ++ [stepValue S (standard S) v a]
  obtain ⟨v, hv, hl⟩ := run_suffix S (S.take p) []
  have he : (S.take p).foldl F [] = v := hv
  rw [List.length_take, min_eq_left hp.le] at hl
  let y := stepValue S (standard S) v (action S p)
  obtain ⟨u, hu, _⟩ := run_suffix S (S.drop (p + 1)) (v ++ [y])
  have hs : values S (standard S) = v ++ ([y] ++ u) := by
    have hd : S = S.take p ++ action S p :: S.drop (p + 1) := by
      rw [action, List.getD_eq_getElem _ _ hp, ← List.drop_eq_getElem_cons hp,
        List.take_append_drop]
    change S.foldl F [] = _
    conv => lhs; arg 3; rw [hd]
    rw [List.foldl_append, he, List.foldl_cons, ← List.append_assoc]
    exact hu
  refine ⟨v, hl, ?_, fun q hq d => ?_⟩
  · rw [valAt, hs, List.getD_eq_getElem?_getD, List.getElem?_append_right hl.le, hl,
      Nat.sub_self]
    rfl
  · rw [valAt, hs, get_prefix _ _ _ d (hq.trans_eq hl.symm)]

private theorem read_value {S : Schedule} {p : ℕ} (hp : p < S.length)
    (hr : (action S p).2.2 = false) : valAt S p = lookup S p (action S p).2.1 := by
  obtain ⟨v, hv, h, e⟩ := val_step hp
  have hs : standard S p = (writes S p (action S p).2.1).getLast? := by
    simp [standard, writes, min_eq_left hp.le]
  rw [h, stepValue, hv, hr, lookup, hs]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hq : (writes S p (action S p).2.1).getLast? with
  | none => rfl
  | some q =>
    exact e q (source_info hq).1 _

private theorem write_value {S : Schedule} {p : ℕ} (hp : p < S.length)
    (hw : (action S p).2.2 = true) :
    valAt S p = .app (action S p).1 (rankIn S p) (inputs S p) := by
  obtain ⟨v, hv, h, e⟩ := val_step hp
  rw [h, stepValue, hw, ite_eq_left rfl, hv, inputs]
  have he : (List.range p).filter (fun q => (action S q).1 == (action S p).1 &&
      !(action S q).2.2) = reads S p := by rw [reads, min_eq_left hp.le]
  rw [he]
  congr 1
  apply List.map_congr_left
  intro r hr
  obtain ⟨hrp, hrS, hrw⟩ := read_info hr
  exact (e r hrp _).trans (read_value hrS hrw)

private theorem final_lookup (S : Schedule) (x : ℕ) :
    finalValue S (standard S) x = lookup S S.length x := by
  have he : (List.range S.length).filter (fun q => (action S q).2.2 && (action S q).2.1 == x) =
      writes S S.length x := by simp [writes]
  rw [finalValue, he, lookup]
  cases hq : (writes S S.length x).getLast? with
  | none => rfl
  | some q =>
    dsimp only
    obtain ⟨u, hu, hlen⟩ := run_suffix S S []
    have hv : values S (standard S) = u := hu
    have hl : q < (values S (standard S)).length := by rw [hv, hlen]; exact (source_info hq).1
    rw [valAt, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl]

private def Agree (R : Links) (S T : Schedule) (p q x y : ℕ) : Prop :=
  match (writes S p x).getLast?, (writes T q y).getLast? with
  | none, none => x = y
  | some i, some j => (i, j) ∈ R
  | _, _ => False

private def Closed (R : Links) (S T : Schedule) : Prop :=
  ∀ z ∈ R, z.1 < S.length ∧ z.2 < T.length ∧
    (action S z.1).2.2 = true ∧ (action T z.2).2.2 = true ∧
    (action S z.1).1 = (action T z.2).1 ∧ rankIn S z.1 = rankIn T z.2 ∧
    List.Forall₂ (fun r s => Agree R S T r s (action S r).2.1 (action T s).2.1)
      (reads S z.1) (reads T z.2)

private def Covers (R : Links) (S T U : Schedule) : Prop :=
  ∀ a ∈ U, Agree R S T S.length T.length a.2.1 a.2.1

private def Matches (R : Links) (S T : Schedule) : Prop :=
  Closed R S T ∧ Covers R S T S ∧ Covers R S T T

-- For soundness the first coordinate alone is a decreasing measure.
private theorem agree_sound {R : Links} {S T : Schedule} {p q x y : ℕ}
    (h : Agree R S T p q x y)
    (e : ∀ i < p, ∀ j, (i, j) ∈ R → valAt S i = valAt T j) :
    lookup S p x = lookup T q y := by
  unfold Agree at h
  unfold lookup
  cases hi : (writes S p x).getLast? <;> cases hj : (writes T q y).getLast? <;>
    simp only [hi, hj] at h ⊢
  · rw [h]
  · exact e _ (source_info hi).1 _ h

private theorem links_sound {R : Links} {S T : Schedule} (h : Closed R S T)
    (p q : ℕ) (hpq : (p, q) ∈ R) : valAt S p = valAt T q := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    obtain ⟨hp, hq, hw, hw', ht, hk, hr⟩ := h (p, q) hpq
    dsimp only at hp hq hw hw' ht hk hr
    rw [write_value hp hw, write_value hq hw', ht, hk, inputs, inputs]
    congr 1
    have hsub : ∀ r ∈ reads S p, r < p := fun _ e => (read_info e).1
    generalize reads S p = rs at hr hsub ⊢
    generalize reads T q = ss at hr ⊢
    induction hr with
    | nil => rfl
    | @cons r s rs ss e _ rec =>
      have hlt := hsub r (by simp)
      rw [List.map_cons, List.map_cons, agree_sound e (fun i hi => ih i (hi.trans hlt)),
        rec (fun u hu => hsub u (by simp [hu]))]

private theorem absent {S : Schedule} {x : ℕ} (h : ¬ ∃ a ∈ S, a.2.1 = x) :
    writes S S.length x = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro q hq
  simp only [writes, min_self, List.mem_filter, List.mem_range, Bool.and_eq_true,
    beq_iff_eq] at hq
  exact h ⟨action S q, by rw [action, List.getD_eq_getElem _ _ hq.1]; exact List.getElem_mem _,
    hq.2.2⟩

private theorem matches_sound {R : Links} {S T : Schedule} (h : Matches R S T) (x : ℕ) :
    finalValue S (standard S) x = finalValue T (standard T) x := by
  rw [final_lookup, final_lookup]
  by_cases hs : ∃ a ∈ S, a.2.1 = x
  · obtain ⟨a, ha, rfl⟩ := hs
    exact agree_sound (h.2.1 a ha) fun i _ => links_sound h.1 i
  by_cases ht : ∃ a ∈ T, a.2.1 = x
  · obtain ⟨a, ha, rfl⟩ := ht
    exact agree_sound (h.2.2 a ha) fun i _ => links_sound h.1 i
  simp [lookup, absent hs, absent ht]

-- For completeness take every pair of writes with the same value. These symbolic terms are
-- used only to prove existence of a short certificate, never computed by the verifier.
private noncomputable def links (S T : Schedule) : Links := by
  classical
  exact (List.range S.length ×ˢ List.range T.length).filter fun z =>
    (action S z.1).2.2 && (action T z.2).2.2 && decide (valAt S z.1 = valAt T z.2)

private theorem links_iff (S T : Schedule) (p q : ℕ) :
    (p, q) ∈ links S T ↔ p < S.length ∧ q < T.length ∧ (action S p).2.2 = true ∧
      (action T q).2.2 = true ∧ valAt S p = valAt T q := by
  simp [links, and_assoc]

private theorem agree_complete {S T : Schedule} {p q x y : ℕ}
    (h : lookup S p x = lookup T q y) : Agree (links S T) S T p q x y := by
  unfold lookup at h
  unfold Agree
  cases hi : (writes S p x).getLast? <;> cases hj : (writes T q y).getLast? <;>
    simp only [hi, hj] at h ⊢
  · exact Value.init.inj h
  · obtain ⟨_, hq, hw⟩ := source_info hj
    rw [write_value hq hw] at h
    contradiction
  · obtain ⟨_, hp, hw⟩ := source_info hi
    rw [write_value hp hw] at h
    contradiction
  · obtain ⟨_, hp, hw⟩ := source_info hi
    obtain ⟨_, hq, hw'⟩ := source_info hj
    exact (links_iff _ _ _ _).mpr ⟨hp, hq, hw, hw', h⟩

private theorem matches_complete {S T : Schedule} (h : ∀ x,
    finalValue S (standard S) x = finalValue T (standard T) x) : Matches (links S T) S T := by
  have he (x : ℕ) : Agree (links S T) S T S.length T.length x x :=
    agree_complete (by simpa only [final_lookup] using h x)
  refine ⟨?_, fun a _ => he a.2.1, fun a _ => he a.2.1⟩
  rintro ⟨p, q⟩ e
  obtain ⟨hp, hq, hw, hw', hv⟩ := (links_iff _ _ _ _).mp e
  rw [write_value hp hw, write_value hq hw'] at hv
  obtain ⟨ht, hk, hr⟩ := Value.app.inj hv
  refine ⟨hp, hq, hw, hw', ht, hk, ?_⟩
  unfold inputs at hr
  have aux (rs ss : List ℕ) (heq : (rs.map fun r => lookup S r (action S r).2.1) =
      ss.map fun s => lookup T s (action T s).2.1) :
      List.Forall₂ (fun r s => Agree (links S T) S T r s (action S r).2.1 (action T s).2.1)
        rs ss := by
    induction rs generalizing ss with
    | nil =>
      cases ss with
      | nil => exact .nil
      | cons => simp at heq
    | cons r rs ih =>
      cases ss with
      | nil => simp at heq
      | cons s ss =>
        simp only [List.map_cons, List.cons.injEq] at heq
        exact .cons (agree_complete heq.1) (ih _ heq.2)
  exact aux _ _ hr

/-! ### Checking links in polynomial time -/

private theorem computesAction {s : A → Schedule} {p : A → ℕ} (hs : Reads s) (hp : Reads p) :
    Reads fun a => action (s a) (p a) := Calc.getD hs hp (0, 0, false)

private theorem computesWrites {s : A → Schedule} {p x : A → ℕ}
    (hs : Reads s) (hp : Reads p) (hx : Reads x) :
    Reads fun a => writes (s a) (p a) (x a) := by
  unfold writes
  apply readsFilter (readsInitial hs hp)
  simp only [Bool.and_eq_true, beq_iff_eq]
  have h := computesAction (s := fun z : A × ℕ => s z.1) hs.lift Reads.self.snd
  exact (checksBit h.snd.snd).and (Checks.eq h.snd.fst hx.lift)

private theorem computesReads {s : A → Schedule} {p : A → ℕ} (hs : Reads s) (hp : Reads p) :
    Reads fun a => reads (s a) (p a) := by
  unfold reads
  apply readsFilter (readsInitial hs hp)
  simp only [Bool.and_eq_true, beq_iff_eq]
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [neg]
  have h := computesAction (s := fun z : A × ℕ => s z.1) hs.lift Reads.self.snd
  exact (Checks.eq h.fst (computesAction hs hp).fst.lift).and (checksBit h.snd.snd).not

private theorem computesRank {s : A → Schedule} {p : A → ℕ} (hs : Reads s) (hp : Reads p) :
    Reads fun a => rankIn (s a) (p a) := by
  unfold rankIn
  apply Calc.length
  apply readsFilter (readsTake hs hp (0, 0, false))
  simp only [beq_iff_eq]
  exact Checks.eq Reads.self.snd.fst (computesAction hs hp).fst.lift

private theorem last_eq (l : List ℕ) : l.getLast? =
    if l.length = 0 then none else some (l.getD l.tail.length 0) := by
  rw [List.getLast?_eq_getElem?, List.length_tail]
  split
  · rename_i h
    simp [List.length_eq_zero_iff.mp h]
  · have h : l.length - 1 < l.length := by omega
    rw [List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]

private theorem testsAgree {r : A → Links} {s t : A → Schedule} {p q x y : A → ℕ}
    (hr : Reads r) (hs : Reads s) (ht : Reads t) (hp : Reads p) (hq : Reads q)
    (hx : Reads x) (hy : Reads y) :
    Checks fun a => Agree (r a) (s a) (t a) (p a) (q a) (x a) (y a) := by
  let u a := writes (s a) (p a) (x a)
  let v a := writes (t a) (q a) (y a)
  have he (a : A) : Agree (r a) (s a) (t a) (p a) (q a) (x a) (y a) ↔
      ((u a).length = 0 ∧ (v a).length = 0 ∧ x a = y a) ∨
      (¬ (u a).length = 0) ∧ (¬ (v a).length = 0) ∧
        ((u a).getD (u a).tail.length 0, (v a).getD (v a).tail.length 0) ∈ r a := by
    unfold Agree
    rw [last_eq, last_eq]
    unfold u v
    by_cases hu : (writes (s a) (p a) (x a)).length = 0 <;>
      by_cases hv : (writes (t a) (q a) (y a)).length = 0 <;>
      simp only [hu, hv, ↓reduceIte, not_true_eq_false, not_false_eq_true, true_and,
        false_and, or_false, false_or]
  simp only [he]
  have hu := computesWrites hs hp hx
  have hv := computesWrites ht hq hy
  have h₁ := Checks.lengthEq hu (Reads.const 0)
  have h₂ := Checks.lengthEq hv (Reads.const 0)
  exact (h₁.and (h₂.and (Checks.eq hx hy))).or (h₁.not.and (h₂.not.and
    (Checks.edge hr (Calc.getD hu (readsLastIndex hu) 0) (Calc.getD hv (readsLastIndex hv) 0))))

private theorem testsClosed {r : A → Links} {s t : A → Schedule} (hr : Reads r)
    (hs : Reads s) (ht : Reads t) : Checks fun a => Closed (r a) (s a) (t a) := by
  unfold Closed
  refine Checks.all hr ?_
  have hp : Reads fun z : A × ℕ × ℕ => z.2.1 := Reads.self.snd.fst
  have hq : Reads fun z : A × ℕ × ℕ => z.2.2 := Reads.self.snd.snd
  have h := computesAction hs.lift hp
  have k := computesAction ht.lift hq
  apply Checks.and (Checks.lt hp (Calc.length hs.lift))
  apply Checks.and (Checks.lt hq (Calc.length ht.lift))
  apply Checks.and (checksBit h.snd.snd)
  apply Checks.and (checksBit k.snd.snd)
  apply Checks.and (Checks.eq h.fst k.fst)
  apply Checks.and (Checks.eq (computesRank hs.lift hp) (computesRank ht.lift hq))
  apply BusRouting.Reads.zip (computesReads hs.lift hp) (computesReads ht.lift hq)
  exact testsAgree hr.lift.lift hs.lift.lift ht.lift.lift Reads.self.snd.fst Reads.self.snd.snd
    (computesAction hs.lift.lift Reads.self.snd.fst).snd.fst
    (computesAction ht.lift.lift Reads.self.snd.snd).snd.fst

private theorem testsCovers {r : A → Links} {s t u : A → Schedule} (hr : Reads r)
    (hs : Reads s) (ht : Reads t) (hu : Reads u) :
    Checks fun a => Covers (r a) (s a) (t a) (u a) := by
  unfold Covers
  apply Checks.all hu
  exact testsAgree hr.lift hs.lift ht.lift (Calc.length hs.lift) (Calc.length ht.lift)
    Reads.self.snd.snd.fst Reads.self.snd.snd.fst

/-! ### Transaction order and the complete check -/

private abbrev Instance := StrictSerializabilityInstance
private abbrev Cert := List ℕ × Links

private def Ordered (S : StepSchedule) (π : List ℕ) : Prop :=
  ∀ i ∈ List.range π.length, ∀ j ∈ List.range π.length,
    AllBefore S (π.getD i 0) (π.getD j 0) → i < j

private def Pass (a : Instance) (c : Cert) : Prop :=
  (∀ s ∈ a.2, s.1 < a.1 ∧ s.2.1.Nodup) ∧
  c.1.Nodup ∧ c.1.length = a.1 ∧
  (∀ t ∈ c.1, t < a.1 ∧ ∃ s ∈ a.2, s.1 = t) ∧ Ordered a.2 c.1 ∧
  Matches c.2 (flatten a.2) (serial (flatten a.2) c.1)

private theorem pass_sound {a : Instance} {c : Cert} (h : Pass a c) :
    WellFormed a ∧ StrictSerializabilityFeasible a := by
  obtain ⟨hs, hd, hl, ht, ho, hm⟩ := h
  have hp : c.1.Perm (List.range a.1) :=
    (List.subperm_of_subset hd (fun t h => List.mem_range.mpr (ht t h).1)).perm_of_length_le
      (by simp [hl])
  have mem (t : ℕ) (h : t < a.1) : t ∈ c.1 := hp.mem_iff.mpr (List.mem_range.mpr h)
  refine ⟨⟨hs, fun t h => (ht t (mem t h)).2⟩, c.1, hp, matches_sound hm, ?_⟩
  intro t h u k hb
  have hi := List.idxOf_lt_length_iff.mpr (mem t h)
  have hj := List.idxOf_lt_length_iff.mpr (mem u k)
  apply ho _ (List.mem_range.mpr hi) _ (List.mem_range.mpr hj)
  rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj,
    List.getElem_idxOf hi, List.getElem_idxOf hj]

private theorem pass_complete {a : Instance} (hw : WellFormed a)
    (hf : StrictSerializabilityFeasible a) :
    ∃ π, π.Perm (List.range a.1) ∧
      Pass a (π, links (flatten a.2) (serial (flatten a.2) π)) := by
  obtain ⟨π, hp, he, ho⟩ := hf
  have hd := hp.nodup_iff.mpr List.nodup_range
  have bound (t : ℕ) (h : t ∈ π) := List.mem_range.mp (hp.mem_iff.mp h)
  refine ⟨π, hp, hw.1, hd, by simpa using hp.length_eq,
    fun t h => ⟨bound t h, hw.2 t (bound t h)⟩, ?_, matches_complete he⟩
  have hi (i : ℕ) (h : i < π.length) : π.idxOf π[i] = i := by
    have h' := List.idxOf_lt_length_iff.mpr (List.getElem_mem h)
    exact congrArg Fin.val (List.nodup_iff_injective_get.mp hd
      (a₁ := ⟨_, h'⟩) (a₂ := ⟨i, h⟩) (List.getElem_idxOf h'))
  intro i h j k hb
  have h₁ := List.mem_range.mp h
  have h₂ := List.mem_range.mp k
  rw [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at hb
  simpa only [hi i h₁, hi j h₂] using
    ho _ (bound _ (List.getElem_mem h₁)) _ (bound _ (List.getElem_mem h₂)) hb

private theorem testsBefore {s : A → StepSchedule} {t u : A → ℕ} (hs : Reads s)
    (ht : Reads t) (hu : Reads u) : Checks fun a => AllBefore (s a) (t a) (u a) := by
  let d : ℕ × List ℕ × Bool := (0, [], false)
  have he (a : A) : AllBefore (s a) (t a) (u a) ↔
      ∀ p ∈ List.range (s a).length, ∀ q ∈ List.range (s a).length,
        ((s a).getD p d).1 = t a → ((s a).getD q d).1 = u a → p < q := by
    simp only [List.mem_range]
    constructor
    · intro h p hp q hq
      rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq]
      exact h ⟨p, hp⟩ ⟨q, hq⟩
    · intro h p q
      have e := h p p.isLt q q.isLt
      rw [List.getD_eq_getElem _ _ p.isLt, List.getD_eq_getElem _ _ q.isLt] at e
      exact e
  simp only [he]
  have hi := readsIndices hs
  refine Checks.all hi (Checks.all hi.lift ?_)
  exact (Checks.eq (Calc.getD hs.lift.lift Reads.self.fst.snd d).fst ht.lift.lift).imp
    ((Checks.eq (Calc.getD hs.lift.lift Reads.self.snd d).fst hu.lift.lift).imp
      (Checks.lt Reads.self.fst.snd Reads.self.snd))

private theorem testsOrdered {s : A → StepSchedule} {l : A → List ℕ} (hs : Reads s)
    (hl : Reads l) : Checks fun a => Ordered (s a) (l a) := by
  unfold Ordered
  have hi := readsIndices hl
  refine Checks.all hi (Checks.all hi.lift ?_)
  exact (testsBefore hs.lift.lift (Calc.getD hl.lift.lift Reads.self.fst.snd 0)
    (Calc.getD hl.lift.lift Reads.self.snd 0)).imp (Checks.lt Reads.self.fst.snd Reads.self.snd)

private theorem computesFlatten {s : A → StepSchedule} (hs : Reads s) :
    Reads fun a => flatten (s a) := by
  unfold flatten
  apply Calc.flatMap hs
  apply Calc.map Reads.self.snd.snd.fst
  exact Reads.self.fst.snd.fst.pair (Reads.self.snd.pair Reads.self.fst.snd.snd.snd)

private theorem computesSerial {s : A → Schedule} {l : A → List ℕ} (hs : Reads s)
    (hl : Reads l) : Reads fun a => serial (s a) (l a) := by
  unfold serial
  apply Calc.flatMap hl
  apply readsFilter hs.lift
  simp only [beq_iff_eq]
  exact Checks.eq Reads.self.snd.fst Reads.self.fst.snd

private theorem testsPass : Checks fun z : Instance × Cert => Pass z.1 z.2 := by
  have hi : Reads fun z : Instance × Cert => z := Reads.self
  have n := hi.fst.fst
  have s := hi.fst.snd
  have l := hi.snd.fst
  have r := hi.snd.snd
  have f := computesFlatten s
  have t := computesSerial f l
  unfold Pass Matches
  apply Checks.and
  · apply Checks.all s
    exact (Checks.lt Reads.self.snd.fst n.lift).and (checksNodup Reads.self.snd.snd.fst)
  apply Checks.and (checksNodup l)
  apply Checks.and (Checks.lengthEq l n)
  apply Checks.and
  · apply Checks.all l
    exact (Checks.lt Reads.self.snd n.lift).and
      (Checks.any s.lift (Checks.eq Reads.self.snd.fst Reads.self.fst.snd))
  exact (testsOrdered s l).and ((testsClosed r f t).and
    ((testsCovers r f t f).and (testsCovers r f t t)))

/-! ### Certificate size and NP membership -/

private theorem flatten_length {x : Word} {a : Instance} (h : bitDecode x = some a) :
    (flatten a.2).length ≤ x.length := by
  obtain ⟨p, r, rfl, _, hr⟩ := decoded_pair_parts h
  have hs := sum_le_of_decode (fun s : ℕ × List ℕ × Bool => s.2.1.length)
    (fun _ _ e => decoded_middle_list_length_le e) hr
  simp only [flatten, List.length_flatMap, List.length_map, List.length_append]
  exact hs.trans (Nat.le_add_left _ _)

private theorem serial_length (S : Schedule) (π : List ℕ) :
    (serial S π).length ≤ π.length * S.length := by
  unfold serial
  induction π with
  | nil => simp
  | cons t π ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
    exact Nat.add_le_add ih (List.length_filter_le _ _)

private noncomputable def certBound : Polynomial ℕ :=
  open Polynomial in 2 * (X * (2 * X + 1)) + 1 + (X * (X * X)) * (6 * (X + X * X) + 3)

private theorem cert_length {x : Word} {a : Instance} (hx : bitDecode x = some a)
    (hw : WellFormed a) {π : List ℕ} (hp : π.Perm (List.range a.1)) :
    (bitEncode (π, links (flatten a.2) (serial (flatten a.2) π))).length ≤
      certBound.eval x.length := by
  have hsub : List.range a.1 ⊆ a.2.map Prod.fst := by
    intro t h
    obtain ⟨s, hs, ht⟩ := hw.2 t (List.mem_range.mp h)
    exact List.mem_map.mpr ⟨s, hs, ht⟩
  have hn : a.1 ≤ x.length := by
    have hh := (List.subperm_of_subset List.nodup_range hsub).length_le
    rw [List.length_range, List.length_map] at hh
    exact hh.trans (decoded_snd_list_length_le hx)
  have hl : π.length ≤ x.length := hp.length_eq.le.trans (by simpa using hn)
  have hπ := bounded_nat_list_encode_length_le π x.length hl fun _ h =>
    (List.mem_range.mp (hp.mem_iff.mp h)).trans_le hn
  let S := flatten a.2
  let T := serial S π
  have hs : S.length ≤ x.length := flatten_length hx
  have ht : T.length ≤ x.length * x.length := (serial_length _ _).trans (Nat.mul_le_mul hl hs)
  have hr : (links S T).length ≤ x.length * (x.length * x.length) := by
    unfold links
    apply (List.length_filter_le _ _).trans
    simpa only [List.length_product, List.length_range] using Nat.mul_le_mul hs ht
  have he := GraphColoring.Verification.witness_length_le (links S T)
    (x.length + x.length * x.length) (by
      rintro ⟨i, j⟩ hij
      obtain ⟨hi, hj, _⟩ := (links_iff _ _ _ _).mp hij
      dsimp only
      omega)
  change (delimit (bitEncode π) ++ bitEncode (links S T)).length ≤ _
  simp only [List.length_append, length_delimit, certBound, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  exact Nat.add_le_add (by omega) (he.trans (Nat.mul_le_mul_right _ hr))

/-- **STRICT SERIALIZABILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem strictSerializability_mem_NP :
    strictSerializabilityDec ∈ Cslib.Complexity.NP := by
  have ha : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_bool)))
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  refine mem_NP_of_checks (good := fun a => WellFormed a ∧ StrictSerializabilityFeasible a)
    ha hc certBound (fun x => ?_) testsPass (fun _ _ h => pass_sound h) ?_
  · cases hx : bitDecode (α := Instance) x <;> simp [strictSerializabilityDec, hx]
  · rintro x a hx ⟨hw, hf⟩
    obtain ⟨π, hp, h⟩ := pass_complete hw hf
    exact ⟨_, h, cert_length hx hw hp⟩

end MetaMathlibExt.Complexity.NPComplete.StrictSerializability
