/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DefectiveSortingNetworkDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith

/-!
# DEFECTIVE SORTING NETWORK belongs to NP

By the zero-one principle it suffices to exhibit a Boolean run with an inversion. The number of
wires is given in binary, so writing even one bit per wire may take too much space. Instead, each
row records the wires set to true among the comparator endpoints and the two wires witnessing the
inversion. Wires not listed are false. Each comparator row records its input; a separate final row
records the output and the inversion. Two parallel scans match the rows with the program and check
the changes between successive rows. They compare indices by value, including on noncanonical
binary encodings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DefectiveSortingNetwork

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Algorithms.Lean.SortingNetworks
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

private abbrev Gate := ℕ × ℕ
private abbrev Row := Gate × List ℕ
private abbrev Certificate := Row × List Row

private def valAt (s : List ℕ) (k : ℕ) : Bool := decide (k ∈ s)

private def Carries (c : Gate) (s t : List ℕ) : Prop :=
  ∀ k ∈ s, k = c.1 ∨ k = c.2 ∨ k ∈ t

private def Step (r q : Row) : Prop :=
  valAt q.2 r.1.1 = (valAt r.2 r.1.1 && valAt r.2 r.1.2) ∧
  valAt q.2 r.1.2 = (valAt r.2 r.1.1 || valAt r.2 r.1.2) ∧
  Carries r.1 r.2 q.2 ∧ Carries r.1 q.2 r.2

private def Matches (n : ℕ) (c : Gate) (r : Row) : Prop :=
  c = r.1 ∧ c.1 < c.2 ∧ c.2 < n

private def Trace (n : ℕ) (cs : List Gate) (z : Row) (rs : List Row) : Prop :=
  List.Forall₂ (Matches n) cs rs ∧ List.Forall₂ Step rs (rs ++ [z]).tail

private def Inversion (n : ℕ) (z : Row) : Prop :=
  z.1.1 < z.1.2 ∧ z.1.2 < n ∧ z.1.1 ∈ z.2 ∧ z.1.2 ∉ z.2

private theorem trace_cons {n : ℕ} {c : Gate} {cs : List Gate} {r z : Row} {rs : List Row} :
    Trace n (c :: cs) z (r :: rs) ↔
      Matches n c r ∧ Step r (rs.headD z) ∧ Trace n cs z rs := by
  have h : rs ++ [z] = rs.headD z :: (rs ++ [z]).tail := by cases rs <;> rfl
  unfold Trace
  rw [List.forall₂_cons, List.cons_append, List.tail_cons]
  conv_lhs => rhs; arg 3; rw [h]
  rw [List.forall₂_cons]
  tauto

private theorem run_cons {n : ℕ} {c : Gate} (cs : List Gate) (v : Fin n → Bool)
    (hi : c.1 < n) (hj : c.2 < n) :
    run (network (n, c :: cs)) v =
      run (network (n, cs)) (comparator ⟨c.1, hi⟩ ⟨c.2, hj⟩ v) := by
  simp [network, run, hi, hj]

private theorem Step.apply {n : ℕ} {c : Gate} {s : List ℕ} {q : Row}
    (h : Step (c, s) q) (hij : c.1 < c.2) (hj : c.2 < n) :
    comparator (⟨c.1, hij.trans hj⟩ : Fin n) ⟨c.2, hj⟩ (fun k => valAt s k.val) =
      fun k => valAt q.2 k.val := by
  obtain ⟨h₁, h₂, hst, hts⟩ := h
  dsimp only at h₁ h₂ hst hts
  funext k
  simp only [comparator, Fin.ext_iff]
  split_ifs with hi hk
  · rw [hi, h₁]
    cases valAt s c.1 <;> cases valAt s c.2 <;> rfl
  · rw [hk, h₂]
    cases valAt s c.1 <;> cases valAt s c.2 <;> rfl
  · simp only [valAt, decide_eq_decide]
    exact ⟨fun hm => ((hst _ hm).resolve_left hi).resolve_left hk,
      fun hm => ((hts _ hm).resolve_left hi).resolve_left hk⟩

private theorem Trace.sound {n : ℕ} {cs : List Gate} {z : Row} {rs : List Row}
    (h : Trace n cs z rs) : WellFormed (n, cs) ∧
      run (network (n, cs)) (fun k => valAt (rs.headD z).2 k.val) =
        fun k => valAt z.2 k.val := by
  induction cs generalizing rs with
  | nil =>
    have hl := h.1.length_eq
    obtain rfl : rs = [] := List.length_eq_zero_iff.mp hl.symm
    exact ⟨by simp [WellFormed], rfl⟩
  | cons c cs ih =>
    cases rs with
    | nil => cases h.1
    | cons r rs =>
      obtain ⟨⟨rfl, hij, hj⟩, hs, ht⟩ := trace_cons.mp h
      obtain ⟨hw, he⟩ := ih ht
      refine ⟨?_, ?_⟩
      · exact List.forall_mem_cons.mpr ⟨⟨hij, hj⟩, hw⟩
      · rw [run_cons cs _ (hij.trans hj) hj]
        change run _ (comparator _ _ (fun k => valAt r.2 k.val)) = _
        rw [Step.apply (c := r.1) (s := r.2) hs hij hj]
        exact he

private theorem feasible_of_trace {n : ℕ} {cs : List Gate} {z : Row} {rs : List Row}
    (h : Trace n cs z rs) (hz : Inversion n z) :
    WellFormed (n, cs) ∧ DefectiveSortingNetworkFeasible (n, cs) := by
  obtain ⟨hw, he⟩ := h.sound
  obtain ⟨hab, hb, ha', hb'⟩ := hz
  refine ⟨hw, fun hsort => ?_⟩
  let f : Bool → ℤ := fun b => if b then 1 else 0
  have hf : Monotone f := by decide
  have hm := hsort (f ∘ fun k => valAt (rs.headD z).2 k.val)
  rw [run_comp hf, he] at hm
  have := hm (show (⟨z.1.1, hab.trans hb⟩ : Fin n) ≤ ⟨z.1.2, hb⟩ from hab.le)
  simp [f, valAt, ha', hb'] at this

/-! ### Constructing a short trace -/

private def snapshot {n : ℕ} (w : List ℕ) (v : Fin n → Bool) : List ℕ :=
  w.filter fun k => if h : k < n then v ⟨k, h⟩ else false

private theorem valAt_snapshot {n : ℕ} {w : List ℕ} (v : Fin n → Bool) {k : ℕ}
    (hk : k < n) (hm : k ∈ w) : valAt (snapshot w v) k = v ⟨k, hk⟩ := by
  simp [valAt, snapshot, hm, hk]

private theorem snapshot_step {n : ℕ} {w : List ℕ} (v : Fin n → Bool) {c : Gate}
    (hij : c.1 < c.2) (hj : c.2 < n) (hiw : c.1 ∈ w) (hjw : c.2 ∈ w) (d : Gate) :
    Step (c, snapshot w v)
      (d, snapshot w (comparator ⟨c.1, hij.trans hj⟩ ⟨c.2, hj⟩ v)) := by
  let i : Fin n := ⟨c.1, hij.trans hj⟩
  let j : Fin n := ⟨c.2, hj⟩
  have same (k : ℕ) (hi : k ≠ c.1) (hk : k ≠ c.2) :
      k ∈ snapshot w v ↔ k ∈ snapshot w (comparator i j v) := by
    simp [snapshot, comparator, Fin.ext_iff, i, j, hi, hk]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [valAt_snapshot _ (hij.trans hj) hiw, valAt_snapshot _ (hij.trans hj) hiw,
      valAt_snapshot _ hj hjw]
    change comparator i j v i = (v i && v j)
    simp only [comparator, ↓reduceIte]
    cases v i <;> cases v j <;> rfl
  · dsimp only
    rw [valAt_snapshot _ hj hjw, valAt_snapshot _ (hij.trans hj) hiw, valAt_snapshot _ hj hjw]
    change comparator i j v j = (v i || v j)
    have hji : j ≠ i := (show i < j from hij).ne'
    simp only [comparator, hji, ↓reduceIte]
    cases v i <;> cases v j <;> rfl
  · intro k hk
    exact or_iff_not_imp_left.mpr fun h₁ => or_iff_not_imp_left.mpr fun h₂ =>
      (same k h₁ h₂).mp hk
  · intro k hk
    exact or_iff_not_imp_left.mpr fun h₁ => or_iff_not_imp_left.mpr fun h₂ =>
      (same k h₁ h₂).mpr hk

private theorem exists_trace {n : ℕ} {cs : List Gate} (hw : WellFormed (n, cs))
    (w : List ℕ) (hc : ∀ c ∈ cs, c.1 ∈ w ∧ c.2 ∈ w) (v : Fin n → Bool) (d : Gate) :
    let z : Row := (d, snapshot w (run (network (n, cs)) v))
    ∃ rs : List Row, Trace n cs z rs ∧ (rs.headD z).2 = snapshot w v ∧
      ∀ r ∈ rs, r.1 ∈ cs ∧ r.2.Sublist w := by
  induction cs generalizing v with
  | nil => exact ⟨[], ⟨.nil, .nil⟩, rfl, by simp⟩
  | cons c cs ih =>
    obtain ⟨hij, hj⟩ := hw c List.mem_cons_self
    obtain ⟨hiw, hjw⟩ := hc c List.mem_cons_self
    let v' := comparator (⟨c.1, hij.trans hj⟩ : Fin n) ⟨c.2, hj⟩ v
    obtain ⟨rs, ht, he, hb⟩ := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))
      (fun a ha => hc a (List.mem_cons_of_mem _ ha)) v'
    dsimp only
    rw [run_cons cs _ (hij.trans hj) hj]
    refine ⟨(c, snapshot w v) :: rs, trace_cons.mpr ⟨⟨rfl, hij, hj⟩, ?_, ht⟩, rfl, ?_⟩
    · let z : Row := (d, snapshot w (run (network (n, cs)) v'))
      have hh : rs.headD z = ((rs.headD z).1, snapshot w v') := Prod.ext rfl he
      change Step _ (rs.headD z)
      rw [hh]
      exact snapshot_step v hij hj hiw hjw _
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨List.mem_cons_self, List.filter_sublist⟩
      · exact ⟨List.mem_cons_of_mem _ (hb r hr).1, (hb r hr).2⟩

private theorem short_trace {n : ℕ} {cs : List Gate} {x : List Bool}
    (hx : bitDecode x = some (n, cs)) (hw : WellFormed (n, cs))
    (hf : DefectiveSortingNetworkFeasible (n, cs)) :
    ∃ (z : Row) (rs : List Row), Trace n cs z rs ∧ Inversion n z ∧
      (bitEncode (z, rs)).length ≤ 32 * (x.length + 1) ^ 3 := by
  have h : ¬ Sorts (network (n, cs)) Bool := fun hs => hf (sorts_of_sorts_bool hs ℤ)
  unfold Sorts Monotone at h
  push Not at h
  obtain ⟨v, a, b, hab, hba⟩ := h
  have hlt : a < b := lt_of_le_of_ne hab fun he => hba.ne (congrArg _ he.symm)
  let w := a.val :: b.val :: (cs.map Prod.fst ++ cs.map Prod.snd)
  have hc : ∀ c ∈ cs, c.1 ∈ w ∧ c.2 ∈ w := by
    intro c hm
    exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map_of_mem hm))),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map_of_mem hm)))⟩
  let u := run (network (n, cs)) v
  let z : Row := ((a.val, b.val), snapshot w u)
  obtain ⟨rs, ht, -, hr⟩ := exists_trace hw w hc v (a.val, b.val)
  have inv : ∀ p q : Bool, p < q → p = false ∧ q = true := by decide
  obtain ⟨hb, ha⟩ := inv (u b) (u a) hba
  refine ⟨z, rs, ht, ⟨hlt, b.isLt, ?_, ?_⟩, ?_⟩
  · simp [z, snapshot, w, ha]
  · simp [z, snapshot, w, hb]
  have hl := decoded_snd_list_length_le hx
  have hn : n.size ≤ x.length := by
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts hx
    rw [← (Option.some.inj hp : decodeNat p = n), List.length_append, length_delimit]
    have := MinimumEquivalentDigraph.size_decodeNat_le p
    omega
  have hbound : ∀ k ∈ w, k < n := by
    intro k hk
    simp only [w, List.mem_cons, List.mem_append, List.mem_map] at hk
    rcases hk with rfl | rfl | ⟨c, hm, rfl⟩ | ⟨c, hm, rfl⟩
    · exact a.isLt
    · exact b.isLt
    · exact (hw c hm).1.trans (hw c hm).2
    · exact (hw c hm).2
  let B := 2 * (3 * x.length + 1) + 1 + (2 * x.length + 2) * (2 * x.length + 1)
  have hrow : ∀ r ∈ z :: rs, (bitEncode r).length ≤ B := by
    rintro ⟨c, s⟩ hm
    have hs : c.1 ∈ w ∧ c.2 ∈ w ∧ s.Sublist w := by
      rcases List.mem_cons.mp hm with he | he
      · simp only [z, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨by simp [w], by simp [w], List.filter_sublist⟩
      · have hh := hr _ he
        exact ⟨(hc c hh.1).1, (hc c hh.1).2, hh.2⟩
    have hsize : ∀ k ∈ w, k.size ≤ x.length := fun k hk =>
      (Nat.size_le_size (hbound k hk).le).trans hn
    change (delimit (bitEncode c) ++ bitEncode s).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
    apply Nat.add_le_add
    · have := hsize _ hs.1
      have := hsize _ hs.2.1
      omega
    · refine (list_nat_encode_length_le s x.length fun k hk =>
        hsize k (hs.2.2.subset hk)).trans (Nat.mul_le_mul_right _ (hs.2.2.length_le.trans ?_))
      simp only [w, List.length_cons, List.length_append, List.length_map]
      omega
  change (bitEncode (z :: rs)).length ≤ _
  refine (MinimumEquivalentDigraph.length_encode_list_le _ B hrow).trans ?_
  rw [List.length_cons, ← ht.1.length_eq]
  refine (Nat.mul_le_mul_right _ (Nat.add_le_add_right hl 1)).trans ?_
  unfold B
  nlinarith only [Nat.zero_le x.length, Nat.zero_le (x.length ^ 2), Nat.zero_le (x.length ^ 3)]

/-! ### Checks on raw bit strings -/

private abbrev Bits := List Bool

private def readWire (s k : Bits) : Bool :=
  anyF (fun i j => decide (decodeNat i = decodeNat j)) k s

private def offGate (r k : Bits) : Bool :=
  decide (decodeNat k = decodeNat (firstFrame (firstFrame r))) ||
  decide (decodeNat k = decodeNat (afterFrame (firstFrame r))) || readWire (afterFrame r) k

private def updateOK (_ctx r q : Bits) : Bool :=
  let i := firstFrame (firstFrame r)
  let j := afterFrame (firstFrame r)
  let s := afterFrame r
  let t := afterFrame q
  (readWire t i == (readWire s i && readWire s j)) &&
    (readWire t j == (readWire s i || readWire s j)) &&
    allF offGate (delimit (firstFrame r) ++ t) s && allF offGate r t

private def gateOK (N c r : Bits) : Bool :=
  decide (decodeNat (firstFrame c) = decodeNat (firstFrame (firstFrame r))) &&
  decide (decodeNat (afterFrame c) = decodeNat (afterFrame (firstFrame r))) &&
  decide (decodeNat (firstFrame c) < decodeNat (afterFrame c)) &&
  decide (decodeNat (afterFrame c) < decodeNat N)

private def inversionOK (N z : Bits) : Bool :=
  let i := firstFrame (firstFrame z)
  let j := afterFrame (firstFrame z)
  decide (decodeNat i < decodeNat j) && decide (decodeNat j < decodeNat N) &&
    readWire (afterFrame z) i && !readWire (afterFrame z) j

private def checkRaw (x w : Bits) : Bool :=
  let z := firstFrame w
  let rs := afterFrame w
  all2 gateOK (firstFrame x) (afterFrame x) rs &&
    all2 updateOK (firstFrame x) rs (afterFrame (rs ++ delimit z)) &&
    inversionOK (firstFrame x) z

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := DefectiveSortingNetworkInstance) p.1).isSome &&
    (bitDecode (α := Certificate) p.2).isSome && checkRaw p.1 p.2

private theorem readWire_eq {s : Bits} {S : List ℕ} (hs : bitDecode s = some S) (k : Bits) :
    readWire s k = valAt S (decodeNat k) := by
  rw [readWire, anyF_decode hs (Q := fun j => decide (decodeNat k = j)) (by
    intro b j hj
    rw [(Option.some.inj hj : decodeNat b = j)])]
  rw [Bool.eq_iff_iff]
  simp [valAt]

private theorem offGate_iff {r s : Bits} {c : Gate} {S T : List ℕ}
    (hc : bitDecode (firstFrame r) = some c) (ht : bitDecode (afterFrame r) = some T)
    (hs : bitDecode s = some S) : allF offGate r s = true ↔ Carries c S T := by
  obtain ⟨hi, hj⟩ := decode_pair_fields hc
  rw [allF_decode hs (Q := fun k => decide (k = c.1) || decide (k = c.2) || valAt T k) (by
    intro b k hk
    rw [offGate, readWire_eq ht, (Option.some.inj hk : decodeNat b = k),
      Option.some.inj hi, Option.some.inj hj])]
  simp [Carries, valAt, or_assoc]

private theorem updateOK_iff {r q : Bits} {R Q : Row} (hr : bitDecode r = some R)
    (hq : bitDecode q = some Q) (ctx : Bits) : updateOK ctx r q = true ↔ Step R Q := by
  obtain ⟨hc, hs⟩ := decode_pair_fields hr
  obtain ⟨hi, hj⟩ := decode_pair_fields hc
  obtain ⟨-, ht⟩ := decode_pair_fields hq
  let t := delimit (firstFrame r) ++ afterFrame q
  have h₁ : bitDecode (firstFrame t) = some R.1 := by simpa [t] using hc
  have h₂ : bitDecode (afterFrame t) = some Q.2 := by simpa [t] using ht
  have hst := offGate_iff h₁ h₂ hs
  unfold t at hst
  simp only [updateOK, Bool.and_eq_true, beq_iff_eq, hst, offGate_iff hc hs ht,
    readWire_eq ht, readWire_eq hs, Option.some.inj hi, Option.some.inj hj, Step, and_assoc]

private theorem gateOK_iff {c r : Bits} {C : Gate} {R : Row} (hc : bitDecode c = some C)
    (hr : bitDecode r = some R) (N : Bits) : gateOK N c r = true ↔ Matches (decodeNat N) C R := by
  obtain ⟨hi, hj⟩ := decode_pair_fields hc
  obtain ⟨ha, hb⟩ := decode_pair_fields (decode_pair_fields hr).1
  simp only [gateOK, Bool.and_eq_true, decide_eq_true_eq, Option.some.inj hi, Option.some.inj hj,
    Option.some.inj ha, Option.some.inj hb, Matches, Prod.ext_iff, and_assoc]

private theorem inversionOK_iff {z : Bits} {Z : Row} (hz : bitDecode z = some Z) (N : Bits) :
    inversionOK N z = true ↔ Inversion (decodeNat N) Z := by
  obtain ⟨hc, hs⟩ := decode_pair_fields hz
  obtain ⟨hi, hj⟩ := decode_pair_fields hc
  simp [inversionOK, readWire_eq hs, Option.some.inj hi, Option.some.inj hj, valAt,
    Inversion, and_assoc]

private theorem shifted_rows {rs z : Bits} {Rs : List Row} {Z : Row}
    (hr : bitDecode rs = some Rs) (hz : bitDecode z = some Z) :
    bitDecode (afterFrame (rs ++ delimit z)) = some (Rs ++ [Z]).tail := by
  obtain ⟨ps, rfl, hp⟩ := MinimumEquivalentDigraph.list_frames hr
  have h : List.Forall₂ (fun p a => bitDecode p = some a) (ps ++ [z]) (Rs ++ [Z]) :=
    List.rel_append hp (.cons hz .nil)
  have he : afterFrame ((ps.map delimit).flatten ++ delimit z) =
      (((ps ++ [z]).tail).map delimit).flatten := by
    cases ps with
    | nil => simpa using afterFrame_delimit z []
    | cons p ps => simp [List.append_assoc]
  rw [he]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_eq_some_iff_forall₂]
  generalize ps ++ [z] = a, Rs ++ [Z] = b at h ⊢
  cases h with
  | nil => exact .nil
  | cons _ h' => exact h'

private theorem parallel_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {R : α → β → Prop} {c xs ys : Bits}
    {as : List α} {bs : List β} (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs)
    (h : ∀ x y a b, bitDecode x = some a → bitDecode y = some b → (P c x y = true ↔ R a b)) :
    all2 P c xs ys = true ↔ List.Forall₂ R as bs := by
  classical
  rw [all2_decode hx hy (Q := fun a b => decide (R a b)) (fun x y a b ha hb =>
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact h x y a b ha hb)),
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall₂_iff_zip]
  refine and_congr_right fun _ => ⟨fun hh a b hab => of_decide_eq_true (hh _ hab), ?_⟩
  rintro hh ⟨a, b⟩ hab
  exact decide_eq_true (hh hab)

private theorem verify_iff {x w : Bits} {n : ℕ} {cs : List Gate} {z : Row} {rs : List Row}
    (hx : bitDecode x = some (n, cs)) (hw : bitDecode w = some (z, rs)) :
    verify (x, w) = true ↔ Trace n cs z rs ∧ Inversion n z := by
  obtain ⟨hn, hc⟩ := decode_pair_fields hx
  obtain ⟨hz, hr⟩ := decode_pair_fields hw
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw, Bool.and_eq_true]
  rw [parallel_iff hc hr (R := Matches (decodeNat (firstFrame x)))
      (fun _ _ _ _ ha hb => gateOK_iff ha hb _),
    parallel_iff hr (shifted_rows hr hz) (R := Step) (fun _ _ _ _ ha hb => updateOK_iff ha hb _),
    inversionOK_iff hz, (Option.some.inj hn : decodeNat (firstFrame x) = n)]
  rfl

/-! ### Polynomial time -/

private theorem polyReadWire {s k : Bits → Bits} (hs : IsPolyTime s) (hk : IsPolyTime k) :
    IsPolyTime fun x => readWire (s x) (k x) :=
  polyAnyF (P := fun i j => decide (decodeNat i = decodeNat j))
    (polyNatEq polyFirstFrame polyAfterFrame) hk hs

private theorem polyUpdate : IsPolyTime fun x => updateOK (firstFrame x)
    (firstFrame (afterFrame x)) (afterFrame (afterFrame x)) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have hoff : IsPolyTime fun x => offGate (firstFrame x) (afterFrame x) :=
    combine Bool.or (combine Bool.or (polyNatEq a ((f.comp f).comp f))
      (polyNatEq a ((f.comp f).comp a))) (polyReadWire (f.comp a) a)
  have r := a.comp f
  have i := (r.comp f).comp f
  have j := (r.comp f).comp a
  have s := r.comp a
  have t := (a.comp a).comp a
  have u := polyReadWire s i
  have v := polyReadWire s j
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine (· == ·) (polyReadWire t i) (combine Bool.and u v))
    (combine (· == ·) (polyReadWire t j) (combine Bool.or u v)))
    (polyAllF hoff (polyPack (r.comp f) t) s)) (polyAllF hoff r t)

private theorem polyCheck {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun p => checkRaw (x p) (w p) := by
  have f := polyFirstFrame
  have a := polyAfterFrame
  have c := a.comp f
  have d := (a.comp a).comp f
  have hg : IsPolyTime fun p => gateOK (firstFrame p) (firstFrame (afterFrame p))
      (afterFrame (afterFrame p)) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatEq (c.comp f) (d.comp f)) (polyNatEq (c.comp a) (d.comp a)))
      (polyNatLt (c.comp f) (c.comp a))) (polyNatLt (c.comp a) f)
  have N := hx.comp f
  have z := hw.comp f
  have rs := hw.comp a
  have i := (z.comp f).comp f
  have j := (z.comp f).comp a
  have hi : IsPolyTime fun p => inversionOK (firstFrame (x p)) (firstFrame (w p)) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyNatLt i j) (polyNatLt j N))
      (polyReadWire (z.comp a) i)) (polyNotB (polyReadWire (z.comp a) j))
  exact combine Bool.and (combine Bool.and (polyAll2 hg N (hx.comp a) rs)
    (polyAll2 polyUpdate N rs ((polyAppend rs (z.comp polyDelimit)).comp a))) hi

private theorem polyVerify : IsPolyTime verify := by
  have gate : PolyDecodable Gate := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have row : PolyDecodable Row := polyDecodable_prod gate (polyDecodable_list polyDecodable_nat)
  have inst : PolyDecodable DefectiveSortingNetworkInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list gate)
  have cert : PolyDecodable Certificate := polyDecodable_prod row (polyDecodable_list row)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ hx) (cert _ hw))
    (polyCheck hx hw)) ?_
  rintro ⟨x, w⟩
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-- **DEFECTIVE SORTING NETWORK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem defectiveSortingNetwork_mem_NP :
    defectiveSortingNetworkDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 32 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DefectiveSortingNetworkInstance) x with
  | none => simp [defectiveSortingNetworkDec, hx, verify]
  | some i =>
    obtain ⟨n, cs⟩ := i
    simp only [defectiveSortingNetworkDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨z, rs, ht, hi, hl⟩ := short_trace hx hw hf
      exact ⟨bitEncode (z, rs), by simpa using hl,
        (verify_iff hx (bitDecode_bitEncode _)).mpr ⟨ht, hi⟩⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some cert =>
        obtain ⟨z, rs⟩ := cert
        exact (verify_iff hx hw).mp hv |>.elim feasible_of_trace

end MetaMathlibExt.Complexity.NPComplete.DefectiveSortingNetwork
