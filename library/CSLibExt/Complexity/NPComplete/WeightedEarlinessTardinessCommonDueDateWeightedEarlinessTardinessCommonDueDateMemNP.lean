/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDateDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Weighted earliness-tardiness about a common due date is in NP

This module proves `weightedEarlinessTardinessCommonDueDate_mem_NP`.

The certificate has one row per job: its start, completion, processing time, deviation
`|C_j - d|`, weighted deviation, the suffix sums of the weighted deviations and of the
processing times, a descending index, and a binary multiplication trace for the weighted
deviation. Jobs of weight zero can be moved after every job of positive weight, so a
yes-instance has a schedule whose start times are bounded by `d + K + n * d`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDate

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)
open DecodedInputTests

private abbrev Bits := List Bool
private abbrev Job := ℕ × ℕ
-- A multiplication row stores the remaining multiplier, its product, and its low bit.
private abbrev Digit := ℕ × ℕ × ℕ
-- Each job row stores its start, completion, processing time, deviation, charge, suffix cost,
-- suffix processing time, descending index, and multiplication trace.
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Digit

private def digitRel (m : ℕ) (p q : Digit) : Prop :=
  (q.2.1 + q.2.1 + (if p.2.2 = 0 then 0 else m) = p.2.1) ∧
    p.2.2 ≤ 1 ∧ q.1 + q.1 + p.2.2 = p.1

private def chain {α : Type} (R : α → α → Prop) (z : α) : List α → Prop
  | [] => True
  | a :: as => R a (as.headD z) ∧ chain R z as

private def digitZero : Digit := (0, 0, 0)

private def mulTraceOK (m n p : ℕ) (xs : List Digit) : Prop :=
  (xs.headD digitZero).1 = n ∧ (xs.headD digitZero).2.1 = p ∧
    chain (digitRel m) digitZero xs

private theorem mulTrace_sound (m : ℕ) (xs : List Digit)
    (h : chain (digitRel m) digitZero xs) :
    (xs.headD digitZero).2.1 = m * (xs.headD digitZero).1 := by
  induction xs with
  | nil => simp [digitZero]
  | cons a as ih =>
    obtain ⟨⟨hp, hb, hn⟩, ht⟩ := h
    have he : (if a.2.2 = 0 then 0 else m) = m * a.2.2 := by
      by_cases h₀ : a.2.2 = 0
      · simp [h₀]
      · have h₁ : a.2.2 = 1 := by omega
        simp [h₁]
    change a.2.1 = m * a.1
    rw [← hp, ih ht, he, ← Nat.mul_add, ← Nat.mul_add, hn]

private def digits (m : ℕ) : ℕ → ℕ → List Digit
  | 0, _ => []
  | k + 1, n => (n, m * n, n % 2) :: digits m k (n / 2)

private theorem digits_head (m k n : ℕ) (h : n < 2 ^ k) :
    ((digits m k n).headD digitZero).1 = n ∧
      ((digits m k n).headD digitZero).2.1 = m * n := by
  cases k with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [digits, digitZero, hn]
  | succ k => exact ⟨rfl, rfl⟩

private theorem digits_ok (m k n : ℕ) (h : n < 2 ^ k) :
    mulTraceOK m n (m * n) (digits m k n) := by
  refine ⟨(digits_head m k n h).1, (digits_head m k n h).2, ?_⟩
  induction k generalizing n with
  | zero => trivial
  | succ k ih =>
    have hd : n / 2 < 2 ^ k := by rw [pow_succ] at h; omega
    have ⟨en, ep⟩ := digits_head m k (n / 2) hd
    refine ⟨⟨?_, by dsimp; omega, ?_⟩, ih _ hd⟩
    · change _ + _ + (if n % 2 = 0 then 0 else m) = m * n
      rw [ep]
      have eb : (if n % 2 = 0 then 0 else m) = m * (n % 2) := by
        by_cases hz : n % 2 = 0
        · simp [hz]
        · have ho : n % 2 = 1 := by omega
          simp [ho]
      rw [eb, ← Nat.mul_add, ← Nat.mul_add]
      congr 1
      omega
    · change _ + _ + n % 2 = n
      rw [en]
      omega

private def rowZero : Row := (0, 0, 0, 0, 0, 0, 0, 0, [])

private abbrev start (r : Row) := r.1
private abbrev finish (r : Row) := r.2.1
private abbrev len (r : Row) := r.2.2.1
private abbrev dev (r : Row) := r.2.2.2.1
private abbrev charge (r : Row) := r.2.2.2.2.1
private abbrev total (r : Row) := r.2.2.2.2.2.1
private abbrev psum (r : Row) := r.2.2.2.2.2.2.1
private abbrev index (r : Row) := r.2.2.2.2.2.2.2.1
private abbrev trace (r : Row) := r.2.2.2.2.2.2.2.2

private def rowRel (p q : Row) : Prop :=
  total p = charge p + total q ∧ psum p = len p + psum q ∧ index p = index q + 1

private def jobOK (d : ℕ) (j : Job) (r : Row) : Prop :=
  0 < j.1 ∧ len r = j.1 ∧ start r + j.1 = finish r ∧
    (finish r + dev r = d ∨ d + dev r = finish r) ∧
    mulTraceOK j.2 (dev r) (charge r) (trace r)

private def separated (p q : Row) : Prop :=
  index p = index q ∨ finish p ≤ start q ∨ finish q ≤ start p

private def checked (i : WeightedEarlinessTardinessCommonDueDateInstance) (rs : List Row) :
    Prop :=
  i.1.length = rs.length ∧
    (∀ p ∈ i.1.zip rs, jobOK i.2.1 p.1 p.2) ∧ chain rowRel rowZero rs ∧
    (∀ p ∈ rs, ∀ q ∈ rs, separated p q) ∧ total (rs.headD rowZero) ≤ i.2.2 ∧
    psum (rs.headD rowZero) ≤ i.2.1

/-! ### Polynomial-time checks on decoded rows -/

section Tests

variable {α β γ : Type} [eα : BitstringEncoding α] [eβ : BitstringEncoding β]
  [eγ : BitstringEncoding γ]

-- Canonicalize only the inputs to operations such as zip that expect canonical encodings.
private theorem readMap {f : α → β} {g : β → γ} (hf : Reads f) (hc : PolyCanonical β)
    (hg : PolyRaw g) : Reads (fun x => g (f x)) := by
  obtain ⟨F, hF, eF⟩ := hf
  obtain ⟨C, hC, eC⟩ := hc
  obtain ⟨G, hG, eG⟩ := hg
  refine ⟨_, (hF.comp hC).comp hG, fun hx => ?_⟩
  simp only [Function.comp_apply, eC _ _ (eF hx), eG, bitDecode_bitEncode]

-- Zip each list with its one-position shift, ending with a fixed terminal row.
private theorem checkChain {l : α → List β} {R : α → β → β → Prop} {z : β}
    (hl : Reads l) (hc : PolyCanonical β)
    (hr : Checks (fun x : α × β × β => R x.1 x.2.1 x.2.2)) :
    Checks (fun x => chain (R x) z (l x)) := by
  have pairs : PolyRaw (fun xs : List β => xs.zip (xs.tail ++ [z])) := by
    have tail : PolyRaw (fun xs : List β => xs.tail) :=
      ((PolyRaw.id (α := List β)).drop_comp (PolyRaw.const 1)).congr fun xs => by
        cases xs <;> rfl
    exact (PolyRaw.id.pair (tail.append (PolyRaw.const [z]))).comp PolyRaw.zip
  have adj (r : β → β → Prop) (xs : List β) :
      chain r z xs ↔ ∀ p ∈ xs.zip (xs.tail ++ [z]), r p.1 p.2 := by
    induction xs with
    | nil => simp [chain]
    | cons a xs ih =>
      cases xs with
      | nil => simp [chain]
      | cons b bs =>
        rw [chain, List.tail_cons, List.cons_append, List.zip_cons_cons, List.forall_mem_cons]
        exact and_congr Iff.rfl ih
  simp only [adj]
  exact Checks.all (readMap hl (polyCanonical_list hc) pairs) hr

private theorem polyDigit {m : α → ℕ} {p q : α → Digit} (hm : Reads m) (hp : Reads p)
    (hq : Reads q) : Checks (fun x => digitRel (m x) (p x) (q x)) := by
  have extra : Reads (fun x => if (p x).2.2 = 0 then 0 else m x) :=
    readMap (hp.snd.snd.pair hm) (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
      (g := fun b => if b.1 = 0 then 0 else b.2) (by fun_prop)
  exact (Checks.eq ((Decoded.Readable.add hq.snd.fst hq.snd.fst).add extra) hp.snd.fst).and
    ((Decoded.Test.le hp.snd.snd (Reads.const 1)).and
      (Checks.eq ((Decoded.Readable.add hq.fst hq.fst).add hp.snd.snd) hp.fst))

private theorem polyJob {d : α → ℕ} {j : α → Job} {r : α → Row} (hd : Reads d)
    (hj : Reads j) (hr : Reads r) : Checks (fun x => jobOK (d x) (j x) (r x)) := by
  have finish := hr.snd.fst
  have dev := hr.snd.snd.snd.fst
  have digits := hr.snd.snd.snd.snd.snd.snd.snd.snd
  have cn := polyCanonical_nat
  have cd : PolyCanonical Digit := polyCanonical_prod cn (polyCanonical_prod cn cn)
  have head := readMap digits (polyCanonical_list cd) (PolyRaw.id.headD_comp digitZero)
  unfold jobOK mulTraceOK
  apply Checks.and (Checks.lt (Reads.const 0) hj.fst)
  apply Checks.and (Checks.eq hr.snd.snd.fst hj.fst)
  apply Checks.and (Checks.eq (Decoded.Readable.add hr.fst hj.fst) finish)
  apply Checks.and ((Checks.eq (Decoded.Readable.add finish dev) hd).or
    (Checks.eq (Decoded.Readable.add hd dev) finish))
  apply Checks.and (Checks.eq head.fst dev)
  apply Checks.and (Checks.eq head.snd.fst hr.snd.snd.snd.snd.fst)
  apply checkChain digits cd
  exact polyDigit hj.snd.lift Reads.self.snd.fst Reads.self.snd.snd

private theorem polyRow {p q : α → Row} (hp : Reads p) (hq : Reads q) :
    Checks (fun x => rowRel (p x) (q x)) := by
  have u := hp.snd.snd.snd.snd.snd
  have v := hq.snd.snd.snd.snd.snd
  exact (Checks.eq u.fst (Decoded.Readable.add hp.snd.snd.snd.snd.fst v.fst)).and
    ((Checks.eq u.snd.fst (Decoded.Readable.add hp.snd.snd.fst v.snd.fst)).and
      (Checks.eq u.snd.snd.fst (Decoded.Readable.add v.snd.snd.fst (Reads.const 1))))

private theorem polySeparated {p q : α → Row} (hp : Reads p) (hq : Reads q) :
    Checks (fun x => separated (p x) (q x)) := by
  apply Checks.or (Checks.eq hp.snd.snd.snd.snd.snd.snd.snd.fst hq.snd.snd.snd.snd.snd.snd.snd.fst)
  exact Checks.or (Decoded.Test.le hp.snd.fst hq.fst) (Decoded.Test.le hq.snd.fst hp.fst)

private theorem polyChecked : Checks (fun z : WeightedEarlinessTardinessCommonDueDateInstance ×
    List Row => checked z.1 z.2) := by
  have h : Reads (fun z : WeightedEarlinessTardinessCommonDueDateInstance × List Row => z) :=
    Reads.self
  have jobs := h.fst.fst
  have rows := h.snd
  have cj := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have cr : PolyCanonical Row := by
    repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  have cs := polyCanonical_list cr
  have paired := readMap (jobs.pair rows) (polyCanonical_prod cj cs) PolyRaw.zip
  have head := readMap rows cs (PolyRaw.id.headD_comp rowZero)
  unfold checked
  apply Checks.and (Checks.lengthEq jobs (Decoded.Readable.len rows))
  apply Checks.and
  · apply Checks.all paired
    exact polyJob h.fst.snd.fst.lift Reads.self.snd.fst Reads.self.snd.snd
  apply Checks.and
  · apply checkChain rows cr
    exact polyRow Reads.self.snd.fst Reads.self.snd.snd
  apply Checks.and
  · apply Checks.all rows
    apply Checks.all rows.lift
    exact polySeparated Reads.self.fst.snd Reads.self.snd
  exact Checks.and (Decoded.Test.le head.snd.snd.snd.snd.snd.fst h.fst.snd.snd)
    (Decoded.Test.le head.snd.snd.snd.snd.snd.snd.fst h.fst.snd.fst)

end Tests

private theorem zip_forall {α β : Type} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {P : α → β → Prop} :
    (∀ p ∈ xs.zip ys, P p.1 p.2) ↔
      ∀ (t : Fin xs.length), P (xs.get t) (ys.get (Fin.cast hlen t)) := by
  constructor
  · intro h t
    have ht : t.val < (xs.zip ys).length := by simp [List.length_zip, ← hlen]
    have hm := h _ (List.getElem_mem ht)
    rw [List.getElem_zip] at hm
    exact hm
  · intro h p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk' : k < xs.length := by simpa [List.length_zip, ← hlen] using hk
    simpa [List.getElem_zip] using h ⟨k, hk'⟩

private theorem chain_totals (rs : List Row) (h : chain rowRel rowZero rs) :
    total (rs.headD rowZero) = (rs.map charge).sum ∧
      psum (rs.headD rowZero) = (rs.map len).sum ∧
      index (rs.headD rowZero) = rs.length := by
  induction rs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons r rs ih =>
    obtain ⟨⟨ht, hp, hi⟩, hr⟩ := h
    obtain ⟨et, ep, ei⟩ := ih hr
    exact ⟨ht.trans (congrArg (charge r + ·) et), hp.trans (congrArg (len r + ·) ep),
      hi.trans (congrArg (· + 1) ei)⟩

private theorem chain_index (rs : List Row) (h : chain rowRel rowZero rs)
    (k : ℕ) (hk : k < rs.length) : index rs[k] = rs.length - k := by
  induction rs generalizing k with
  | nil => simp at hk
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := h
    cases k with
    | zero =>
      have h₂ := hr.2.2
      rw [(chain_totals rs ht).2.2] at h₂
      simpa using h₂
    | succ k =>
      simpa [Nat.succ_sub_succ_eq_sub] using ih ht k (by simpa using hk)

private theorem sum_rows {n : ℕ} {rs : List Row} (hlen : n = rs.length)
    (a : Fin n → ℕ) (f : Row → ℕ) (h : ∀ t, a t = f (rs.get (Fin.cast hlen t))) :
    ∑ t, a t = (rs.map f).sum := by
  calc
    _ = ∑ t, f (rs.get (Fin.cast hlen t)) := Finset.sum_congr rfl (fun t _ => h t)
    _ = ∑ t : Fin rs.length, f (rs.get t) :=
      Fintype.sum_equiv (finCongr hlen) _ _ (fun _ => rfl)
    _ = ((List.ofFn rs.get).map f).sum := by rw [List.map_ofFn, Fin.sum_ofFn]; rfl
    _ = (rs.map f).sum := by rw [List.ofFn_get]

private theorem list_sum_get {α : Type} (l : List α) (g : α → ℕ) :
    (l.map g).sum = ∑ t : Fin l.length, g (l.get t) := by
  calc
    _ = ((List.ofFn l.get).map g).sum := by rw [List.ofFn_get]
    _ = _ := by rw [List.map_ofFn, Fin.sum_ofFn]; rfl

private theorem natAbs_sub (c d : ℕ) : ((c : ℤ) - d).natAbs = (c - d) + (d - c) := by
  omega

private theorem checked_sound {i : WeightedEarlinessTardinessCommonDueDateInstance}
    {rs : List Row} (h : checked i rs) :
    WellFormed i ∧ WeightedEarlinessTardinessCommonDueDateFeasible i := by
  obtain ⟨hlen, hj, hc, hp, ht, hs⟩ := h
  let r (t : Fin i.1.length) : Row := rs.get (Fin.cast hlen t)
  have hj' (t : Fin i.1.length) : jobOK i.2.1 (i.1.get t) (r t) := (zip_forall hlen).mp hj t
  have hidx (t : Fin i.1.length) : index (r t) = rs.length - t.val := chain_index rs hc _ _
  have hpair (t u : Fin i.1.length) : separated (r t) (r u) :=
    hp _ (List.get_mem _ _) _ (List.get_mem _ _)
  have hcost (t : Fin i.1.length) : (i.1.get t).2 *
      (((start (r t) + (i.1.get t).1 : ℕ) : ℤ) - i.2.1).natAbs = charge (r t) := by
    obtain ⟨_, _, he, hd, hm⟩ := hj' t
    obtain ⟨hn, hv, hh⟩ := hm
    have hmul := mulTrace_sound (i.1.get t).2 (trace (r t)) hh
    rw [hn, hv] at hmul
    rw [hmul, he, natAbs_sub]
    congr 1
    omega
  refine ⟨⟨?_, ?_⟩, ⟨fun t => start (r t), ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hx
    exact (hj' ⟨k, hk'⟩).1
  · rw [list_sum_get]
    calc
      _ = (rs.map len).sum := sum_rows hlen _ _ (fun t => (hj' t).2.1.symm)
      _ = psum (rs.headD rowZero) := (chain_totals rs hc).2.1.symm
      _ ≤ i.2.1 := hs
  · intro t u hne
    have et := (hj' t).2.2.1
    have eu := (hj' u).2.2.1
    have ht' := t.isLt
    have hu' := u.isLt
    rcases hpair t u with hh | hh | hh
    · rw [hidx, hidx] at hh
      exact absurd (Fin.ext (by omega)) hne
    · left
      change start (r t) + (i.1.get t).1 ≤ start (r u)
      omega
    · right
      change start (r u) + (i.1.get u).1 ≤ start (r t)
      omega
  · calc
      _ = (rs.map charge).sum := sum_rows hlen _ _ hcost
      _ = total (rs.headD rowZero) := (chain_totals rs hc).1.symm
      _ ≤ i.2.2 := ht

private def completion (z : Job × ℕ) : ℕ := z.2 + z.1.1

private def plen (z : Job × ℕ) : ℕ := z.1.1

private def devOf (d : ℕ) (z : Job × ℕ) : ℕ := (completion z - d) + (d - completion z)

private def cost (d : ℕ) (z : Job × ℕ) : ℕ := z.1.2 * devOf d z

private def makeRow (d fuel : ℕ) (z : Job × ℕ) (zs : List (Job × ℕ)) : Row :=
  (z.2, completion z, plen z, devOf d z, cost d z, cost d z + (zs.map (cost d)).sum,
    plen z + (zs.map plen).sum, zs.length + 1, digits z.1.2 fuel (devOf d z))

private def makeRows (d fuel : ℕ) : List (Job × ℕ) → List Row
  | [] => []
  | z :: zs => makeRow d fuel z zs :: makeRows d fuel zs

@[simp] private theorem makeRows_length (d fuel : ℕ) (zs : List (Job × ℕ)) :
    (makeRows d fuel zs).length = zs.length := by
  induction zs <;> simp_all [makeRows]

private theorem makeRows_head (d fuel : ℕ) (zs : List (Job × ℕ)) :
    total ((makeRows d fuel zs).headD rowZero) = (zs.map (cost d)).sum ∧
      psum ((makeRows d fuel zs).headD rowZero) = (zs.map plen).sum ∧
      index ((makeRows d fuel zs).headD rowZero) = zs.length := by
  cases zs <;> exact ⟨rfl, rfl, rfl⟩

private theorem makeRows_chain (d fuel : ℕ) (zs : List (Job × ℕ)) :
    chain rowRel rowZero (makeRows d fuel zs) := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨ht, hp, hi⟩ := makeRows_head d fuel zs
    exact ⟨⟨congrArg (cost d z + ·) ht.symm, congrArg (plen z + ·) hp.symm,
      congrArg (· + 1) hi.symm⟩, ih⟩

private theorem makeRows_get (d fuel : ℕ) (zs : List (Job × ℕ)) (k : ℕ)
    (hk : k < zs.length) :
    ∃ tl, (makeRows d fuel zs)[k]'(by simpa using hk) = makeRow d fuel zs[k] tl := by
  induction zs generalizing k with
  | nil => simp at hk
  | cons z zs ih =>
    cases k with
    | zero => exact ⟨zs, rfl⟩
    | succ k =>
      obtain ⟨tl, ht⟩ := ih k (by simpa using hk)
      exact ⟨tl, ht⟩

private theorem cost_eq (d : ℕ) (z : Job × ℕ) :
    cost d z = z.1.2 * (((z.2 + z.1.1 : ℕ) : ℤ) - d).natAbs := by
  rw [cost, devOf, completion, natAbs_sub]

private theorem cost_sum {i : WeightedEarlinessTardinessCommonDueDateInstance}
    (S : Fin i.1.length → ℕ) :
    ((List.ofFn fun t => (i.1.get t, S t)).map (cost i.2.1)).sum =
      ∑ t, (i.1.get t).2 * (((S t + (i.1.get t).1 : ℕ) : ℤ) - i.2.1).natAbs := by
  rw [List.map_ofFn, Fin.sum_ofFn]
  exact Finset.sum_congr rfl (fun t _ => cost_eq _ _)

private theorem plen_sum {i : WeightedEarlinessTardinessCommonDueDateInstance}
    (S : Fin i.1.length → ℕ) :
    ((List.ofFn fun t => (i.1.get t, S t)).map plen).sum = (i.1.map Prod.fst).sum := by
  rw [List.map_ofFn, Fin.sum_ofFn, list_sum_get]
  rfl

private theorem makeRows_checked {i : WeightedEarlinessTardinessCommonDueDateInstance}
    {S : Fin i.1.length → ℕ} (hw : WellFormed i)
    (hs : ∀ j k, j ≠ k → S j + (i.1.get j).1 ≤ S k ∨ S k + (i.1.get k).1 ≤ S j)
    (hb : ∑ j, (i.1.get j).2 * (((S j + (i.1.get j).1 : ℕ) : ℤ) - i.2.1).natAbs ≤ i.2.2)
    {fuel : ℕ} (hfuel : ∀ t, devOf i.2.1 (i.1.get t, S t) < 2 ^ fuel) :
    checked i (makeRows i.2.1 fuel (List.ofFn fun t => (i.1.get t, S t))) := by
  let zs := List.ofFn fun t => (i.1.get t, S t)
  let rs := makeRows i.2.1 fuel zs
  have hlen : i.1.length = rs.length := by simp [rs, zs]
  have hrAt (t : Fin i.1.length) : ∃ tl, rs.get (Fin.cast hlen t) =
      makeRow i.2.1 fuel (i.1.get t, S t) tl := by
    obtain ⟨tl, ht⟩ := makeRows_get i.2.1 fuel zs t.val (by simp [zs])
    exact ⟨tl, by simpa [rs, zs] using ht⟩
  refine ⟨hlen, (zip_forall hlen).mpr ?_, makeRows_chain _ fuel zs, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨tl, ht⟩ := hrAt t
    rw [ht]
    refine ⟨hw.1 _ (List.get_mem _ t), rfl, rfl, ?_, digits_ok _ _ _ (hfuel t)⟩
    change (S t + (i.1.get t).1) + devOf i.2.1 (i.1.get t, S t) = i.2.1 ∨
      i.2.1 + devOf i.2.1 (i.1.get t, S t) = S t + (i.1.get t).1
    simp only [devOf, completion]
    omega
  · intro p hp q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hq
    let t : Fin i.1.length := ⟨k, by simpa [hlen] using hk⟩
    let u : Fin i.1.length := ⟨l, by simpa [hlen] using hl⟩
    by_cases he : t = u
    · have : k = l := congrArg Fin.val he
      subst l
      exact Or.inl rfl
    · obtain ⟨tl, ht⟩ := hrAt t
      obtain ⟨ul, hu⟩ := hrAt u
      change separated (rs.get (Fin.cast hlen t)) (rs.get (Fin.cast hlen u))
      rw [ht, hu]
      exact Or.inr (hs t u he)
  · change total ((makeRows i.2.1 fuel zs).headD rowZero) ≤ i.2.2
    rw [(makeRows_head _ fuel zs).1, cost_sum]
    exact hb
  · change psum ((makeRows i.2.1 fuel zs).headD rowZero) ≤ i.2.1
    rw [(makeRows_head _ fuel zs).2.1, plen_sum]
    exact hw.2

private theorem normalize {i : WeightedEarlinessTardinessCommonDueDateInstance}
    (hw : WellFormed i) (hf : WeightedEarlinessTardinessCommonDueDateFeasible i) :
    ∃ S : Fin i.1.length → ℕ,
      (∀ j k, j ≠ k → S j + (i.1.get j).1 ≤ S k ∨ S k + (i.1.get k).1 ≤ S j) ∧
      ∑ j, (i.1.get j).2 * (((S j + (i.1.get j).1 : ℕ) : ℤ) - i.2.1).natAbs ≤ i.2.2 ∧
      ∀ t, S t + (i.1.get t).1 ≤ i.2.1 + i.2.2 + i.1.length * i.2.1 := by
  obtain ⟨S, hs, hc⟩ := hf
  have hp (t : Fin i.1.length) : (i.1.get t).1 ≤ i.2.1 :=
    (List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem i.1 t))).trans hw.2
  have hpos (t : Fin i.1.length) (h : 0 < (i.1.get t).2) :
      S t + (i.1.get t).1 ≤ i.2.1 + i.2.2 := by
    have h₁ := (Finset.single_le_sum
      (f := fun j => (i.1.get j).2 * (((S j + (i.1.get j).1 : ℕ) : ℤ) - i.2.1).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans hc
    have h₂ := Int.le_natAbs (a := ((S t + (i.1.get t).1 : ℕ) : ℤ) - i.2.1)
    generalize (((S t + (i.1.get t).1 : ℕ) : ℤ) - i.2.1).natAbs = e at h₁ h₂
    have h₃ : e ≤ (i.1.get t).2 * e := Nat.le_mul_of_pos_left _ h
    omega
  have hstep (t : Fin i.1.length) (k : ℕ) (hk : t.val < k) :
      t.val * i.2.1 + (i.1.get t).1 ≤ k * i.2.1 := by
    have := Nat.mul_le_mul_right i.2.1 (show t.val + 1 ≤ k from hk)
    rw [Nat.succ_mul] at this
    have := hp t
    omega
  let T (t : Fin i.1.length) : ℕ :=
    if 0 < (i.1.get t).2 then S t else i.2.1 + i.2.2 + t.val * i.2.1
  refine ⟨T, ?_, ?_, ?_⟩
  · intro j k hjk
    by_cases hj : 0 < (i.1.get j).2 <;> by_cases hk : 0 < (i.1.get k).2
    · simpa only [T, hj, hk, ↓reduceIte] using hs j k hjk
    · simp only [T, hj, hk, ↓reduceIte]
      exact Or.inl ((hpos j hj).trans (Nat.le_add_right _ _))
    · simp only [T, hj, hk, ↓reduceIte]
      exact Or.inr ((hpos k hk).trans (Nat.le_add_right _ _))
    · simp only [T, hj, hk, ↓reduceIte]
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with h | h
      · have := hstep j k h
        exact Or.inl (by omega)
      · have := hstep k j h
        exact Or.inr (by omega)
  · refine le_trans (Finset.sum_le_sum fun t _ => ?_) hc
    by_cases h : 0 < (i.1.get t).2
    · simp only [T, h, ↓reduceIte, le_refl]
    · rw [Nat.eq_zero_of_not_pos h]
      simp
  · intro t
    by_cases h : 0 < (i.1.get t).2
    · simp only [T, h, ↓reduceIte]
      exact (hpos t h).trans (Nat.le_add_right _ _)
    · simp only [T, h, ↓reduceIte]
      have := hstep t i.1.length t.isLt
      omega

private theorem digits_length_bound (B m k n : ℕ) (hB : 1 ≤ B) (hn : n < 2 ^ B)
    (hp : m * n < 2 ^ B) : (bitEncode (digits m k n)).length ≤ k * (10 * B + 5) := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have e₁ : n.size ≤ B := Nat.size_le.mpr hn
    have e₂ : (m * n).size ≤ B := Nat.size_le.mpr hp
    have e₃ : (n % 2).size ≤ B := by
      exact (Nat.size_le.mpr (show n % 2 < 2 ^ 1 by omega)).trans hB
    have hn' : n / 2 ≤ n := Nat.div_le_self _ _
    have ht := ih (n / 2) (hn'.trans_lt hn) ((Nat.mul_le_mul_left _ hn').trans_lt hp)
    change (delimit (bitEncode (n, m * n, n % 2)) ++
      bitEncode (digits m k (n / 2))).length ≤ (k + 1) * (10 * B + 5)
    simp only [List.length_append, length_delimit, length_bitEncode_prod,
      BinaryNatEncoding.length_bitEncode, Nat.add_mul]
    omega

private theorem rows_length_bound (d B : ℕ) (zs : List (Job × ℕ)) (hB : 1 ≤ B)
    (hz : zs.length ≤ B) (hc : (zs.map (cost d)).sum < 2 ^ B)
    (hp : (zs.map plen).sum < 2 ^ B)
    (h : ∀ z ∈ zs, completion z < 2 ^ B ∧ devOf d z < 2 ^ B) :
    (bitEncode (makeRows d B zs)).length ≤
      zs.length * (2 * (16 * B + 8 + B * (10 * B + 5)) + 1) := by
  induction zs with
  | nil => exact Nat.zero_le _
  | cons z zs ih =>
    have ⟨he, hv⟩ := h z (by simp)
    simp only [List.map_cons, List.sum_cons] at hc hp
    have hc' : cost d z < 2 ^ B := by omega
    have hs : z.2 < 2 ^ B := by simp only [completion] at he; omega
    have hl : plen z < 2 ^ B := by omega
    have hi : (zs.length + 1).size ≤ B :=
      Nat.size_le.mpr ((show zs.length + 1 ≤ B from hz).trans_lt (Nat.lt_two_pow_self))
    have hd := digits_length_bound B z.1.2 B (devOf d z) hB hv hc'
    have hr := ih (by simpa using Nat.le_of_succ_le hz) (by omega) (by omega)
      (fun a ha => h a (by simp [ha]))
    have hb : (bitEncode (makeRow d B z zs)).length ≤ 16 * B + 8 + B * (10 * B + 5) := by
      simp only [makeRow, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      have hs' := Nat.size_le.mpr hs
      have he' := Nat.size_le.mpr he
      have hl' := Nat.size_le.mpr hl
      have hv' := Nat.size_le.mpr hv
      have hc'' := Nat.size_le.mpr hc'
      have hc''' := Nat.size_le.mpr hc
      have hp' := Nat.size_le.mpr hp
      omega
    change (delimit (bitEncode (makeRow d B z zs)) ++ bitEncode (makeRows d B zs)).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem size_le_of_decode {s : Bits} {n : ℕ} (h : bitDecode s = some n) :
    n.size ≤ s.length + 1 := by
  have hs := Cslib.Complexity.FramedCNF.length_normalizeNat_le s
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj h,
    BinaryNatEncoding.length_encodeNat] at hs
  exact hs

private theorem certificate_short {x : Bits}
    {i : WeightedEarlinessTardinessCommonDueDateInstance} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.1 < 2 ^ (x.length + 1) ∧ i.2.2 < 2 ^ (x.length + 1) := by
  obtain ⟨js, k, he, _, hk⟩ := decoded_pair_parts hx
  obtain ⟨db, kb, he₂, hd, hkk⟩ := decoded_pair_parts hk
  have hlen : k.length ≤ x.length := by rw [he, List.length_append]; omega
  have hlen₂ : db.length ≤ k.length ∧ kb.length ≤ k.length := by
    rw [he₂, List.length_append, length_delimit]; omega
  exact ⟨decoded_fst_list_length_le hx,
    Nat.size_le.mp ((size_le_of_decode hd).trans (by omega)),
    Nat.size_le.mp ((size_le_of_decode hkk).trans (by omega))⟩

private theorem checked_complete {x : Bits} {i : WeightedEarlinessTardinessCommonDueDateInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i)
    (hf : WeightedEarlinessTardinessCommonDueDateFeasible i) :
    ∃ rows, checked i rows ∧ (bitEncode rows).length ≤
      (Polynomial.C 200 * (Polynomial.X + Polynomial.C 2) ^ 3 : Polynomial ℕ).eval x.length := by
  obtain ⟨S, hs, hb, hM⟩ := normalize hw hf
  let B := 2 * x.length + 3
  let zs := List.ofFn fun t => (i.1.get t, S t)
  let rows := makeRows i.2.1 B zs
  obtain ⟨hn, hd, hK⟩ := certificate_short hx
  have hY : x.length < 2 ^ x.length := Nat.lt_two_pow_self
  rw [pow_succ] at hd hK
  have hB : 2 ^ B = 8 * (2 ^ x.length * 2 ^ x.length) := by
    rw [show B = x.length + x.length + 3 by omega, pow_add, pow_add]
    ring
  have hMB : i.2.1 + i.2.2 + i.1.length * i.2.1 < 2 ^ B := by
    rw [hB]
    have hnd : i.1.length * i.2.1 ≤ 2 ^ x.length * (2 ^ x.length * 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
    nlinarith
  have hcomp (t : Fin i.1.length) :
      completion (i.1.get t, S t) < 2 ^ B ∧ devOf i.2.1 (i.1.get t, S t) < 2 ^ B := by
    have := hM t
    simp only [devOf, completion]
    constructor <;> omega
  have hb' : (bitEncode rows).length ≤
      zs.length * (2 * (16 * B + 8 + B * (10 * B + 5)) + 1) := by
    apply rows_length_bound i.2.1 B zs (by omega) (by simp [zs, B]; omega)
    · rw [cost_sum]
      omega
    · rw [plen_sum]
      have := hw.2
      omega
    · intro z hz
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
      have ht : k < i.1.length := by simpa [zs] using hk
      simpa [zs] using hcomp ⟨k, ht⟩
  refine ⟨rows, makeRows_checked hw hs hb (fun t => (hcomp t).2), hb'.trans ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X]
  have hlen : zs.length ≤ x.length := by simp [zs]; omega
  calc
    _ ≤ x.length * (2 * (16 * B + 8 + B * (10 * B + 5)) + 1) := Nat.mul_le_mul_right _ hlen
    _ ≤ 200 * (x.length + 2) ^ 3 := by
      dsimp only [B]
      nlinarith only [Nat.zero_le x.length, Nat.zero_le (x.length ^ 2),
        Nat.zero_le (x.length ^ 3)]

/-- **WEIGHTED EARLINESS-TARDINESS ABOUT A COMMON DUE DATE belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem weightedEarlinessTardinessCommonDueDate_mem_NP :
    weightedEarlinessTardinessCommonDueDateDec ∈ Cslib.Complexity.NP
    := by
  classical
  have hi : PolyDecodable WeightedEarlinessTardinessCommonDueDateInstance := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hr : PolyDecodable (List Row) := by
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  refine mem_NP_of_checks (check := checked)
    (good := fun i => WellFormed i ∧ WeightedEarlinessTardinessCommonDueDateFeasible i)
    hi hr (Polynomial.C 200 * (Polynomial.X + Polynomial.C 2) ^ 3) (fun x => ?_)
    polyChecked (fun _ _ h => checked_sound h) (fun _ _ hx hg => checked_complete hx hg.1 hg.2)
  cases hx : bitDecode (α := WeightedEarlinessTardinessCommonDueDateInstance) x <;>
    simp [weightedEarlinessTardinessCommonDueDateDec, hx]

end MetaMathlibExt.Complexity.NPComplete.WeightedEarlinessTardinessCommonDueDate
