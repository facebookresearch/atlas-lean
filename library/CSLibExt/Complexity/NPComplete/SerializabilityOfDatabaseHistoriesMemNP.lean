/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistoriesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Fold
import Mathlib.Data.List.Nodup

/-!
# Serializability of database histories belongs to NP

A certificate consists of a serial history and a list of transactions containing the final
transaction and closed under reads-from in both histories. The verifier compares reads-from on
that list.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open scoped Polynomial

private abbrev Instance := SerializabilityOfDatabaseHistoriesInstance
private abbrev Op := ℕ × Bool
private abbrev History := List Op
private abbrev Cert := History × List ℕ

private def listedVars (i : Instance) : List ℕ :=
  i.2.1.flatMap fun s => s.1 ++ s.2

private def txns (i : Instance) : List ℕ := List.range (numTxns i + 2)

private theorem readsFrom_writer_mem {i : Instance} {h : History} (hh : IsHistory (numTxns i) h)
    {j t x : ℕ} (hr : ReadsFrom i h j t x) : t ∈ txns i := by
  have hm := List.mem_of_find?_eq_some hr.2
  have ht : (t, true) ∈ augment i h := (List.take_sublist _ _).mem (List.mem_reverse.mp hm)
  have ht' : t = numTxns i ∨ (t, true) ∈ h ∨ t = numTxns i + 1 := by
    simpa [augment] using ht
  simp only [txns, List.mem_range]
  rcases ht' with ht | ht | ht
  · omega
  · have := hh.2.2.1 _ ht
    omega
  · omega

private theorem readWrite_mem_listedVars {i : Instance} {t : ℕ} (ht : t < numTxns i)
    {x : ℕ} (hx : x ∈ (i.2.1.getD t ([], [])).1 ∨ x ∈ (i.2.1.getD t ([], [])).2) :
    x ∈ listedVars i := by
  rw [List.getD_eq_getElem _ _ ht] at hx
  exact List.mem_flatMap.mpr ⟨_, List.getElem_mem ht, List.mem_append.mpr hx⟩

private theorem readsFrom_unlisted {i : Instance} {h : History} (hh : IsHistory (numTxns i) h)
    {j t x : ℕ} (hx : x ∉ listedVars i) :
    ReadsFrom i h j t x ↔ j = numTxns i + 1 ∧ t = numTxns i ∧ x < i.1 := by
  have hr : x ∈ readSet i j ↔ j = numTxns i + 1 ∧ x < i.1 := by
    unfold readSet
    split
    · rename_i hj
      have hn : x ∉ (i.2.1.getD j ([], [])).1 :=
        fun hm => hx (readWrite_mem_listedVars hj (Or.inl hm))
      exact iff_of_false hn (fun h => by omega)
    · split <;> simp_all
  by_cases hj : j = numTxns i + 1
  · subst j
    let n := numTxns i
    let beforeFinal : History := (n, false) :: (n, true) :: h
    have he : augment i h = beforeFinal ++ [(n + 1, false), (n + 1, true)] := rfl
    have hn : (n + 1, false) ∉ beforeFinal := by
      simp only [beforeFinal, List.mem_cons, Prod.mk.injEq, and_true, Bool.false_eq_true, and_false,
        false_or, not_or]
      exact ⟨by omega, fun hm => Nat.not_lt_of_ge (by omega) (hh.2.2.1 _ hm)⟩
    have hp : (augment i h).take ((augment i h).idxOf (n + 1, false)) = beforeFinal := by
      rw [he, List.idxOf_append_of_notMem hn, List.idxOf_cons_self]
      simp
    let writes (o : Op) := o.2 && decide (x ∈ writeSet i o.1)
    have hh' : h.reverse.find? writes = none := by
      apply List.find?_eq_none.mpr
      intro o ho ht
      have ht' : o.1 < numTxns i := hh.2.2.1 _ (List.mem_reverse.mp ho)
      have hm : x ∈ writeSet i o.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).2
      rw [writeSet, ite_eq_left ht'] at hm
      exact hx (readWrite_mem_listedVars ht' (Or.inr hm))
    unfold ReadsFrom
    rw [hp, hr]
    change (n + 1 = n + 1 ∧ x < i.1) ∧ beforeFinal.reverse.find? writes = some (t, true) ↔ _
    have hf : beforeFinal.reverse.find? writes = if x < i.1 then some (n, true) else none := by
      rw [show beforeFinal.reverse = h.reverse ++ [(n, true), (n, false)] by
        simp [beforeFinal, List.reverse_cons, List.append_assoc], List.find?_append, hh']
      by_cases hk : x < i.1 <;> simp [writes, writeSet, n, hk]
    rw [hf]
    by_cases hk : x < i.1 <;> simp [hk, eq_comm, n]
  · simp [ReadsFrom, hr, hj]

private def ClosedAgreement (i : Instance) (h : History) (live : List ℕ) : Prop :=
  numTxns i ∈ live ∧ numTxns i + 1 ∈ live ∧
  ∀ j ∈ live, ∀ t ∈ txns i, ∀ x ∈ listedVars i,
    (ReadsFrom i i.2.2 j t x ↔ ReadsFrom i h j t x) ∧
    (ReadsFrom i i.2.2 j t x → t ∈ live)

private theorem closedAgreement_sound {i : Instance} {h : History} {live : List ℕ}
    (hi : IsHistory (numTxns i) i.2.2) (hh : IsHistory (numTxns i) h)
    (hc : ClosedAgreement i h live) :
    (∀ t, Live i i.2.2 t ↔ Live i h t) ∧
    ∀ j t x, Live i i.2.2 j → (ReadsFrom i i.2.2 j t x ↔ ReadsFrom i h j t x) := by
  obtain ⟨hn, hf, hc⟩ := hc
  have agree {j t x : ℕ} (hj : j ∈ live) :
      (ReadsFrom i i.2.2 j t x ↔ ReadsFrom i h j t x) ∧
      (ReadsFrom i i.2.2 j t x → t ∈ live) := by
    by_cases hx : x ∈ listedVars i
    · by_cases ht : t ∈ txns i
      · exact hc j hj t ht x hx
      · have h₁ : ¬ ReadsFrom i i.2.2 j t x := fun hr => ht (readsFrom_writer_mem hi hr)
        have h₂ : ¬ ReadsFrom i h j t x := fun hr => ht (readsFrom_writer_mem hh hr)
        simp [h₁, h₂]
    · rw [readsFrom_unlisted hi hx, readsFrom_unlisted hh hx]
      exact ⟨Iff.rfl, fun h' => h'.2.1 ▸ hn⟩
  have forward {t : ℕ} (ht : Live i i.2.2 t) : t ∈ live ∧ Live i h t := by
    induction ht with
    | refl => exact ⟨hf, .refl⟩
    | tail _ hr ih =>
      obtain ⟨x, hx⟩ := hr
      exact ⟨(agree ih.1).2 hx, ih.2.tail ⟨x, (agree ih.1).1.mp hx⟩⟩
  have backward {t : ℕ} (ht : Live i h t) : t ∈ live ∧ Live i i.2.2 t := by
    induction ht with
    | refl => exact ⟨hf, .refl⟩
    | tail _ hr ih =>
      obtain ⟨x, hx⟩ := hr
      have hy := (agree ih.1).1.mpr hx
      exact ⟨(agree ih.1).2 hy, ih.2.tail ⟨x, hy⟩⟩
  exact ⟨fun _ => ⟨fun ht => (forward ht).2, fun ht => (backward ht).2⟩,
    fun _ _ _ hj => (agree (forward hj).1).1⟩

private noncomputable def liveCertificate (i : Instance) : List ℕ :=
  open Classical in (txns i).filter fun t => decide (t = numTxns i ∨ Live i i.2.2 t)

private theorem closedAgreement_complete {i : Instance} {h : History}
    (hr : ∀ j t x, Live i i.2.2 j → (ReadsFrom i i.2.2 j t x ↔ ReadsFrom i h j t x)) :
    ClosedAgreement i h (liveCertificate i) := by
  classical
  have hm (t : ℕ) : t ∈ liveCertificate i ↔ t ∈ txns i ∧ (t = numTxns i ∨ Live i i.2.2 t) := by
    simp [liveCertificate]
  refine ⟨(hm _).mpr ⟨by simp [txns], Or.inl rfl⟩,
    (hm _).mpr ⟨by simp [txns], Or.inr .refl⟩, ?_⟩
  intro j hj t ht x _
  rcases ((hm j).mp hj).2 with hj | hj
  · subst j
    have he : readSet i (numTxns i) = [] := by simp [readSet]
    simp [ReadsFrom, he]
  · exact ⟨hr j t x hj, fun h' => (hm t).mpr ⟨ht, Or.inr (hj.tail ⟨x, h'⟩)⟩⟩

/-- On an encoded list and index, return the entry or a fixed default in raw
polynomial time by `PolyRaw.dropTakeOne` and a head lookup. -/
public theorem rawGetD {α : Type} [BitstringEncoding α] (d : α) :
    PolyRaw (fun p : List α × ℕ => p.1.getD p.2 d) :=
  (PolyRaw.headD_comp PolyRaw.dropTakeOne d).congr fun ⟨l, j⟩ => by
    simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_drop,
      List.getD_eq_getElem?_getD]

/-- For a raw polynomial-time list and a raw polynomial-time predicate on
the input and one entry, testing all entries takes raw polynomial time by `PolyRaw.foldl`. -/
public theorem rawAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α × β → Bool} (hl : PolyRaw l) (hp : PolyRaw p) :
    PolyRaw (fun a => (l a).all fun b => p (a, b)) := by
  have step := PolyRaw.boolOp Bool.and (PolyRaw.fst (α := Bool) (β := Bool)) PolyRaw.snd
  have fold := PolyRaw.foldl step (1 : ℕ[X]) (by intro c l; simp [PolyRaw.encode_bool])
  have spec (l : List Bool) (b : Bool) : l.foldl (· && ·) b = (b && l.all id) := by
    induction l generalizing b with
    | nil => simp
    | cons x xs ih => simp [ih, Bool.and_assoc]
  exact ((PolyRaw.const true).pair (PolyRaw.listMap (f := fun a b => p (a, b)) hl hp)
    |>.comp fold).congr fun a => by simp [spec, List.all_map]

/-- Boolean equality of two raw polynomial-time natural-number outputs is
raw polynomial-time by `PolyRaw.natEq`. -/
public theorem rawEq {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a == g a) :=
  ((hf.pair hg).comp PolyRaw.natEq).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

private def setCheck (i : Instance) (t x : ℕ) (write : Bool) : Bool :=
  if t < numTxns i then
    let s := i.2.1.getD t ([], [])
    (if write then s.2 else s.1).contains x
  else (t == (if write then numTxns i else numTxns i + 1)) && decide (x < i.1)

private theorem setCheck_spec (i : Instance) (t x : ℕ) (write : Bool) :
    setCheck i t x write = true ↔ x ∈ (if write then writeSet i t else readSet i t) := by
  cases write <;> by_cases h : t < numTxns i <;>
    simp [setCheck, readSet, writeSet, h]

private def readsFromCheck (i : Instance) (h : History) (j t x : ℕ) : Bool :=
  let a := augment i h
  let p := (a.take (a.idxOf (j, false))).reverse
  let q := p.filter fun o => o.2 && setCheck i o.1 x true
  setCheck i j x false && (q.headD (0, false) == (t, true))

private theorem readsFromCheck_spec (i : Instance) (h : History) (j t x : ℕ) :
    readsFromCheck i h j t x = true ↔ ReadsFrom i h j t x := by
  have hw (o : Op) : setCheck i o.1 x true = decide (x ∈ writeSet i o.1) :=
    Bool.eq_iff_iff.mpr (by simpa using setCheck_spec i o.1 x true)
  simp only [readsFromCheck, ReadsFrom, Bool.and_eq_true, beq_iff_eq,
    List.headD_eq_head?_getD, List.head?_filter, hw]
  rw [show setCheck i j x false = true ↔ x ∈ readSet i j from setCheck_spec i j x false]
  cases hh : ((augment i h).take ((augment i h).idxOf (j, false))).reverse.find?
    (fun o => o.2 && decide (x ∈ writeSet i o.1)) <;> simp

private def historyCheck (i : Instance) (h : History) : Bool :=
  let n := numTxns i
  decide (h.dedup = h) && (h.length == 2 * n) && h.all (fun o => decide (o.1 < n)) &&
    (List.range n).all (fun t => decide (h.idxOf (t, false) < h.idxOf (t, true)))

private theorem historyCheck_spec (i : Instance) (h : History) :
    historyCheck i h = true ↔ IsHistory (numTxns i) h := by
  simp only [historyCheck, IsHistory, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.mem_range, List.dedup_eq_self, and_assoc]

private def wellFormedCheck (i : Instance) : Bool :=
  decide (0 < numTxns i) && (listedVars i).all (fun x => decide (x < i.1)) &&
    historyCheck i i.2.2

private theorem wellFormedCheck_spec (i : Instance) : wellFormedCheck i = true ↔ WellFormed i := by
  simp only [wellFormedCheck, WellFormed, listedVars, List.all_flatMap, List.all_append,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, historyCheck_spec, and_assoc]

private def serialCheck (i : Instance) (h : History) : Bool :=
  (List.range (numTxns i)).all fun t => h.idxOf (t, true) == h.idxOf (t, false) + 1

private theorem serialCheck_spec (i : Instance) (h : History) :
    serialCheck i h = true ↔ IsSerial (numTxns i) h := by
  simp [serialCheck, IsSerial]

private def agreesAt (i : Instance) (h : History) (live : List ℕ) (j t x : ℕ) : Bool :=
  let a := readsFromCheck i i.2.2 j t x
  let b := readsFromCheck i h j t x
  (a == b) && (!a || live.contains t)

private def agreementCheck (i : Instance) (h : History) (live : List ℕ) : Bool :=
  live.contains (numTxns i) && live.contains (numTxns i + 1) &&
    live.all (fun j => (txns i).all fun t => (listedVars i).all (agreesAt i h live j t))

private theorem agreementCheck_spec (i : Instance) (h : History) (live : List ℕ) :
    agreementCheck i h live = true ↔ ClosedAgreement i h live := by
  have cell (j t x : ℕ) :
      agreesAt i h live j t x = true ↔
        (ReadsFrom i i.2.2 j t x ↔ ReadsFrom i h j t x) ∧ (ReadsFrom i i.2.2 j t x → t ∈ live) := by
    simp only [agreesAt]
    rw [← readsFromCheck_spec, ← readsFromCheck_spec (i := i) (h := h)]
    cases readsFromCheck i i.2.2 j t x <;> cases readsFromCheck i h j t x <;> simp
  simp only [agreementCheck, ClosedAgreement, List.all_eq_true, Bool.and_eq_true, cell,
    List.contains_iff_mem]
  tauto

private abbrev Verification := Instance × Cert

private def verificationCheck (z : Verification) : Bool :=
  wellFormedCheck z.1 && historyCheck z.1 z.2.1 && serialCheck z.1 z.2.1 &&
    agreementCheck z.1 z.2.1 z.2.2

attribute [local fun_prop] PolyRaw.reverse

private theorem rawVerificationCheck : PolyRaw verificationCheck := by
  have htxns : PolyRaw txns := by
    -- Count the initial and final transactions too, so the range is over a list length.
    change PolyRaw (fun i : Instance => List.range (([], []) :: ([], []) :: i.2.1).length)
    fun_prop
  unfold verificationCheck wellFormedCheck historyCheck serialCheck agreementCheck agreesAt
    readsFromCheck setCheck augment listedVars numTxns
  simp only [Bool.false_eq_true, ↓reduceIte, List.contains_eq_mem, Bool.beq_eq_decide_eq]
  fun_prop

private theorem verificationCheck_spec (i : Instance) (h : History) (live : List ℕ) :
    verificationCheck (i, h, live) = true ↔ WellFormed i ∧ IsHistory (numTxns i) h ∧
      IsSerial (numTxns i) h ∧ ClosedAgreement i h live := by
  simp only [verificationCheck, Bool.and_eq_true, wellFormedCheck_spec, historyCheck_spec,
    serialCheck_spec, agreementCheck_spec]
  tauto

private noncomputable def certBound : Polynomial ℕ :=
  2 * (2 * Polynomial.X * (4 * Polynomial.X + 5)) + 1 +
    (Polynomial.X + 2) * (2 * (Polynomial.X + 2) + 1)

private theorem certificate_length {i : Instance} {h : History} (hh : IsHistory (numTxns i) h) :
    (bitEncode (h, liveCertificate i)).length ≤ certBound.eval (bitEncode i).length := by
  let n := (bitEncode i).length
  have hn : numTxns i ≤ n := decoded_middle_list_length_le (bitDecode_bitEncode i)
  rw [PolyRaw.length_encode_prod]
  simp only [certBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _) ?_
  · change (bitEncode h).length ≤ 2 * n * (4 * n + 5)
    rw [show 4 * n + 5 = 2 * (2 * n + 2) + 1 by omega]
    refine (PolyRaw.length_encode_list_le h (2 * n + 2) ?_).trans
      (Nat.mul_le_mul_right _ (by rw [hh.2.1]; omega))
    intro o ho
    have hs : o.1.size ≤ n :=
      Nat.size_le.mpr (((hh.2.2.1 o ho).trans_le hn).trans n.lt_two_pow_self)
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, PolyRaw.encode_bool,
      List.length_cons, List.length_nil]
    omega
  · apply bounded_nat_list_encode_length_le
    · apply (List.length_filter_le _ _).trans
      rw [txns, List.length_range]
      exact Nat.add_le_add_right hn 2
    · intro t ht
      exact (List.mem_range.mp (List.mem_of_mem_filter ht)).trans_le (Nat.add_le_add_right hn 2)

/-- **SERIALIZABILITY OF DATABASE HISTORIES belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem serializabilityOfDatabaseHistories_mem_NP :
    serializabilityOfDatabaseHistoriesDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_list polyCanonical_nat
  have ch : PolyCanonical History := polyCanonical_list (polyCanonical_prod polyCanonical_nat
    polyCanonical_bool)
  have dn := polyDecodable_list polyDecodable_nat
  have dh : PolyDecodable History := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    polyDecodable_bool)
  refine mem_NP_of_polyRaw (P := fun i : Instance =>
    WellFormed i ∧ SerializabilityOfDatabaseHistoriesFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn cn)) ch))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn dn)) dh))
    (polyCanonical_prod ch cn) (polyDecodable_prod dh dn) ?_ rawVerificationCheck ?_ certBound ?_
  · intro x
    cases hx : bitDecode (α := Instance) x <;> simp [serializabilityOfDatabaseHistoriesDec, hx]
  · rintro i ⟨h, live⟩ hv
    obtain ⟨hw, hh, hs, he⟩ := (verificationCheck_spec i h live).mp hv
    exact ⟨hw, h, hh, hs, closedAgreement_sound hw.2.2 hh he⟩
  · rintro i ⟨hw, h, hh, hs, _, he⟩
    exact ⟨(h, liveCertificate i), (verificationCheck_spec _ _ _).mpr
      ⟨hw, hh, hs, closedAgreement_complete he⟩, certificate_length hh⟩

end MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories
