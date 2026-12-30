/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Undirected flow with lower bounds belongs to NP

A certificate lists directed transfers `(u, v, amount)`. We sum all entries for a given
ordered pair, so repetitions cannot defeat a capacity or direction check. We also sum by
head or tail to verify conservation at the endpoints of the listed edges and net inflow
at the sink. Isolated vertices need no certificate, even when the binary vertex count is
exponential in the input length.

The loop below selects one binary summand per frame and uses the target field of the
PARTITION to SUBSET-SUM reduction to add them. This also counts occurrences of an endpoint
pair, so the same machinery checks simplicity of the graph on noncanonical inputs.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBounds

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Input := UndirectedFlowWithLowerBoundsInstance
private abbrev Edge := ℕ × ℕ × ℕ × ℕ
private abbrev Transfer := ℕ × ℕ × ℕ

/-! ### Summation on framed data -/

private def pack (a b : Bits) := delimit a ++ b

private def gather (g : Bits → Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let xs := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame s)
  if xs.isEmpty then s else pack c (pack (afterFrame xs) (pack (g c (firstFrame xs)) acc))

private def result (s : Bits) :=
  firstFrame (Partition.reduceToSubsetSum (afterFrame (afterFrame s)))

/-- **Seeded sum over frames.** For a list of framed payloads `xs`, add the binary natural
`seed` to the sum of the binary naturals `g c b` over its payloads `b`, with fixed context `c`.
The result is a binary natural. See `total_decode` for the specification on decoded lists. -/
def total (g : List Bool → List Bool → List Bool) (c xs seed : List Bool) :=
  let s := pack c (pack xs (delimit seed))
  result ((gather g)^[(bitEncode s).length + 1] s)

/-- **Polynomial time for a seeded sum over frames.** The context, list and seed must be
polynomial-time bit-string maps. The summand must take polynomial time on a framed context
followed by a payload and output at most one bit more than the payload, on all inputs. -/
theorem polyTotal {g : List Bool → List Bool → List Bool}
    (hg : IsPolyTime fun s => g (firstFrame s) (afterFrame s))
    (hl : ∀ c x, (g c x).length ≤ x.length + 1)
    {C X B : List Bool → List Bool} (hc : IsPolyTime C) (hx : IsPolyTime X) (hb : IsPolyTime B) :
    IsPolyTime fun s => total g (C s) (X s) (B s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hXs := hA.comp hF
  have hEmit : IsPolyTime fun s => g (firstFrame s) (firstFrame (firstFrame (afterFrame s))) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hF (hXs.comp hF)).comp hg
  have hid : IsPolyTime fun s : Bits => s := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hStep : IsPolyTime (gather g) :=
    polyIte (hXs.comp polyIsEmpty) hid
      (polyPack hF (polyPack (hXs.comp hA) (polyPack hEmit (hA.comp hA))))
  have hLoop := hStep.iterate 15 (by
    intro s
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    have := length_frames (afterFrame s)
    have := length_frames (firstFrame (afterFrame s))
    have := hl (firstFrame s) (firstFrame (firstFrame (afterFrame s)))
    simp only [gather, pack]
    split
    · omega
    · simp only [List.length_append, length_delimit]
      omega)
  exact ((polyPack hc (polyPack hx (hb.comp StreamScan.polyDelimit))).comp hLoop).comp
    (((hA.comp hA).comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp hF)

private theorem gather_correct (g : Bits → Bits → Bits) (c : Bits) (k : ℕ)
    (bs acc : List Bits) (hk : bs.length ≤ k) :
    decodeNat (result ((gather g)^[k]
      (pack c (pack (bs.map delimit).flatten (acc.map delimit).flatten)))) =
      (acc.map decodeNat).sum + (bs.map fun b => decodeNat (g c b)).sum := by
  induction k generalizing bs acc with
  | zero =>
    have : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, result, pack, Partition.reduceToSubsetSum, decode_list_nat,
      undelimitBlocks_flatten_delimit, Cslib.Complexity.Karp.encodeSS]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases bs with
    | nil => simpa [gather, pack] using ih [] acc (by simp)
    | cons b bs =>
      have hn : (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
        cases b <;> simp [delimit]
      have h := ih bs (g c b :: acc) (by simpa using hk)
      simp only [gather, pack, List.map_cons, List.flatten_cons, firstFrame_delimit,
        afterFrame_delimit, hn, Bool.false_eq_true, ite_false, List.sum_cons] at h ⊢
      omega

/-- **Reading a seeded sum on a decoded list.** If `xs` decodes to `as` and, at context `c`,
`g` gives the value of `f` on every decodable payload, the value of `total g c xs seed` is
the value of `seed` plus the sum of `f` over `as`. -/
theorem total_decode {α : Type} [BitstringEncoding α] {xs : List Bool} {as : List α}
    (h : bitDecode xs = some as) {g : List Bool → List Bool → List Bool} {c seed : List Bool}
    {f : α → ℕ}
    (he : ∀ b a, bitDecode b = some a → decodeNat (g c b) = f a) :
    decodeNat (total g c xs seed) = decodeNat seed + (as.map f).sum := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hmap : (bs.map fun b => decodeNat (g c b)) = as.map f := by
    have hf := List.mapM_eq_some_iff_forall₂.mp hm
    clear hb h hm
    induction hf with
    | nil => rfl
    | cons ha _ ih => simp [he _ _ ha, ih]
  have hlen := blocks_length_le hb
  rw [blocks_decode_sound hb] at hlen ⊢
  unfold total
  rw [← hmap]
  simpa only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using
    gather_correct g c ((bitEncode (pack c (pack (bs.map delimit).flatten (delimit seed)))).length
      + 1) bs [seed] (by rw [length_bitEncode_bits]; simp only [pack, List.length_append,
        length_delimit]; omega)

/-! ### Flow semantics of a list of transfers -/

private def incident (i : Input) (u v : ℕ) : Prop :=
  (u, v) ∈ endpoints i ∨ (v, u) ∈ endpoints i

private def amount (C : List Transfer) (u v : ℕ) : ℕ :=
  (C.map fun d => if d.1 = u ∧ d.2.1 = v then d.2.2 else 0).sum

private def incoming (C : List Transfer) (v : ℕ) : ℕ :=
  (C.map fun d => if d.2.1 = v then d.2.2 else 0).sum

private def outgoing (C : List Transfer) (v : ℕ) : ℕ :=
  (C.map fun d => if d.1 = v then d.2.2 else 0).sum

private def balanced (i : Input) (C : List Transfer) (v : ℕ) : Prop :=
  v = i.2.2.1 ∨ v = i.2.2.2.1 ∨ incoming C v = outgoing C v

private def legal (C : List Transfer) (e : Edge) : Prop :=
  let a := amount C e.1 e.2.1
  let b := amount C e.2.1 e.1
  (a = 0 ∨ b = 0) ∧ (e.2.2.1 ≤ a ∨ e.2.2.1 ≤ b) ∧ a ≤ e.2.2.2 ∧ b ≤ e.2.2.2

private def passes (i : Input) (C : List Transfer) : Prop :=
  WellFormed i ∧ (∀ e ∈ i.2.1, legal C e) ∧
    (∀ d ∈ C, incident i d.1 d.2.1 ∧ balanced i C d.1 ∧ balanced i C d.2.1) ∧
    i.2.2.2.2 + outgoing C i.2.2.2.1 ≤ incoming C i.2.2.2.1

private theorem edgeFacts {i : Input} (hw : WellFormed i) {e : Edge} (he : e ∈ i.2.1) :
    e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧ (e.2.1, e.1) ∉ endpoints i :=
  hw.1.2 _ (List.mem_map_of_mem (f := fun x : Edge => (x.1, x.2.1)) he)

private theorem incident_bounds {i : Input} (hw : WellFormed i) {u v : ℕ}
    (h : incident i u v) : u < i.1 ∧ v < i.1 := by
  rcases h with h | h
  · exact ⟨(hw.1.2 _ h).1, (hw.1.2 _ h).2.1⟩
  · exact ⟨(hw.1.2 _ h).2.1, (hw.1.2 _ h).1⟩

private theorem record_symm (i : Input) (u v : ℕ) : edgeRecord i u v = edgeRecord i v u := by
  unfold edgeRecord
  congr 1
  funext e
  simp only [or_comm]

private theorem no_record {i : Input} {u v : ℕ} (h : ¬incident i u v) :
    edgeRecord i u v = none := by
  refine List.find?_eq_none.mpr fun e he hm => h ?_
  simp only [decide_eq_true_eq] at hm
  rcases hm with hm | hm
  · exact Or.inl (List.mem_map.mpr ⟨e, he, Prod.ext hm.1 hm.2⟩)
  · exact Or.inr (List.mem_map.mpr ⟨e, he, Prod.ext hm.1 hm.2⟩)

private theorem record_of_mem {i : Input} (hw : WellFormed i) {e : Edge} (he : e ∈ i.2.1) :
    edgeRecord i e.1 e.2.1 = some e := by
  unfold edgeRecord
  cases h : List.find? _ _ with
  | none => exact (List.find?_eq_none.mp h e he (by simp)).elim
  | some d =>
    have hd := List.mem_of_find?_eq_some h
    have hm := List.find?_some h
    simp only [decide_eq_true_eq] at hm
    rcases hm with hm | hm
    · exact congrArg some (List.inj_on_of_nodup_map hw.1.1 hd he (Prod.ext hm.1 hm.2))
    · exact ((edgeFacts hw he).2.2.2 (List.mem_map.mpr ⟨d, hd, Prod.ext hm.1 hm.2⟩)).elim

private theorem rowSums {i : Input} (hw : WellFormed i) {C : List Transfer}
    (hs : ∀ d ∈ C, incident i d.1 d.2.1) (v : Fin i.1) :
    (∑ u : Fin i.1, amount C u v) = incoming C v ∧
      (∑ u : Fin i.1, amount C v u) = outgoing C v := by
  induction C with
  | nil => simp [amount, incoming, outgoing]
  | cons d C ih =>
    obtain ⟨ha, hb⟩ := incident_bounds hw (hs d List.mem_cons_self)
    obtain ⟨hi, ho⟩ := ih fun a h => hs a (List.mem_cons_of_mem _ h)
    have h₁ (u : Fin i.1) : d.1 = u.val ↔ (⟨d.1, ha⟩ : Fin i.1) = u := by rw [Fin.ext_iff]
    have h₂ (u : Fin i.1) : d.2.1 = u.val ↔ (⟨d.2.1, hb⟩ : Fin i.1) = u := by rw [Fin.ext_iff]
    simp only [amount, incoming, outgoing, List.map_cons, List.sum_cons,
      Finset.sum_add_distrib] at hi ho ⊢
    rw [hi, ho]
    constructor
    · by_cases h : d.2.1 = v.val <;> simp [h, h₁]
    · by_cases h : d.1 = v.val <;> simp [h, h₂]

private theorem bounds_of_passes {i : Input} {C : List Transfer} (hp : passes i C)
    (u v : ℕ) : amount C u v ≤ capacity i u v ∧
      (incident i u v → (amount C u v = 0 ∨ amount C v u = 0) ∧
        lowerBound i u v ≤ max (amount C u v) (amount C v u)) := by
  by_cases h : incident i u v
  · rcases h with h | h
    · obtain ⟨e, he, eq⟩ := List.mem_map.mp h
      cases eq
      simp only [capacity, lowerBound, record_of_mem hp.1 he, Option.map_some, Option.getD_some,
        le_max_iff]
      obtain ⟨hd, hl, hc, -⟩ := hp.2.1 e he
      exact ⟨hc, fun _ => ⟨hd, hl⟩⟩
    · obtain ⟨e, he, eq⟩ := List.mem_map.mp h
      cases eq
      simp only [capacity, lowerBound, record_symm i e.2.1 e.1, record_of_mem hp.1 he,
        Option.map_some, Option.getD_some, le_max_iff]
      obtain ⟨hd, hl, -, hc⟩ := hp.2.1 e he
      exact ⟨hc, fun _ => ⟨hd.symm, hl.symm⟩⟩
  · have hz : amount C u v = 0 := by
      refine List.sum_eq_zero fun a ha => ?_
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
      exact ite_eq_right fun ⟨hu, hv⟩ => h (hu ▸ hv ▸ (hp.2.2.1 d hd).1)
    exact ⟨hz ▸ Nat.zero_le _, fun hi => (h hi).elim⟩

private theorem sound {i : Input} {C : List Transfer} (hp : passes i C) :
    UndirectedFlowWithLowerBoundsFeasible i := by
  obtain ⟨hs, ht, -⟩ := hp.1.2.2
  have hr := rowSums hp.1 (C := C) fun d hd => (hp.2.2.1 d hd).1
  refine ⟨hs, ht, fun u v => amount C u v, ⟨fun _ _ => Nat.cast_nonneg _, ?_, ?_⟩, ?_, ?_⟩
  · exact fun u v => (Nat.cast_le.mpr (bounds_of_passes hp u v).1)
  · intro v hvs hvt
    have he : incoming C v = outgoing C v := by
      by_contra hn
      have hb : ¬balanced i C v := fun h => h.elim (fun e => hvs (Fin.ext e))
        (fun h => h.elim (fun e => hvt (Fin.ext e)) hn)
      apply hn
      have hz : ∀ d ∈ C, d.1 ≠ v.val ∧ d.2.1 ≠ v.val := fun d hd =>
        ⟨fun h => hb (h ▸ (hp.2.2.1 d hd).2.1), fun h => hb (h ▸ (hp.2.2.1 d hd).2.2)⟩
      exact congrArg List.sum (List.map_congr_left fun d hd => by simp [(hz d hd).1, (hz d hd).2])
    have h := (hr v).1.trans (he.trans (hr v).2.symm)
    dsimp only
    exact_mod_cast h
  · exact fun u v h => (bounds_of_passes hp u v).2 h.2
  · apply le_sub_iff_add_le.mpr
    have h := hp.2.2.2
    rw [← (hr ⟨_, ht⟩).1, ← (hr ⟨_, ht⟩).2] at h
    exact_mod_cast h


/-! ### A sparse witness and its size -/

private def arcs (i : Input) := (endpoints i ++ (endpoints i).map Prod.swap).dedup

private theorem mem_arcs (i : Input) (u v : ℕ) : (u, v) ∈ arcs i ↔ incident i u v := by
  simp [arcs, incident]

private def certificate (i : Input) (F : ℕ → ℕ → ℕ) : List Transfer :=
  (arcs i).map fun p => (p.1, p.2, F p.1 p.2)

private theorem amount_certificate (i : Input) {F : ℕ → ℕ → ℕ}
    (hc : ∀ u v, F u v ≤ capacity i u v) (u v : ℕ) :
    amount (certificate i F) u v = F u v := by
  have hn : (arcs i).Nodup := List.nodup_dedup _
  have hh (p : ℕ × ℕ) : p.1 = u ∧ p.2 = v ↔ p = (u, v) := by rw [Prod.ext_iff]
  simp only [amount, certificate, List.map_map, Function.comp_def, hh,
    ← List.sum_toFinset _ hn, Finset.sum_ite_eq', List.mem_toFinset, mem_arcs]
  split
  · rfl
  · rename_i h
    have hn' : ¬incident i u v := fun hv => h (List.mem_toFinset.mpr ((mem_arcs i u v).mpr hv))
    symm
    simpa [capacity, no_record hn'] using hc u v

private theorem complete {i : Input} (hw : WellFormed i)
    (hf : UndirectedFlowWithLowerBoundsFeasible i) :
    ∃ F : ℕ → ℕ → ℕ, (∀ u v, F u v ≤ capacity i u v) ∧ passes i (certificate i F) := by
  obtain ⟨hs, ht, f, ⟨-, hcap, hcons⟩, hdir, hval⟩ := hf
  let F (u v : ℕ) := if hu : u < i.1 then if hv : v < i.1 then f ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0
  have hc : ∀ u v, F u v ≤ capacity i u v := by
    intro u v
    unfold F
    split_ifs with hu hv
    · have h := hcap ⟨u, hu⟩ ⟨v, hv⟩
      dsimp only at h
      exact_mod_cast h
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  have hd : ∀ d ∈ certificate i F, incident i d.1 d.2.1 := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
    exact (mem_arcs i p.1 p.2).mp hp
  have hr (v : Fin i.1) : (∑ u, f u v) = incoming (certificate i F) v ∧
      (∑ u, f v u) = outgoing (certificate i F) v := by
    simpa [amount_certificate i hc, F] using rowSums hw hd v
  have hb (v : Fin i.1) : balanced i (certificate i F) v := by
    unfold balanced
    by_cases hv : v.val = i.2.2.1
    · exact Or.inl hv
    by_cases ht' : v.val = i.2.2.2.1
    · exact Or.inr (Or.inl ht')
    right; right
    rw [← (hr v).1, ← (hr v).2]
    have h := hcons v (fun h => hv (congrArg Fin.val h)) (fun h => ht' (congrArg Fin.val h))
    dsimp only at h
    exact_mod_cast h
  refine ⟨F, hc, hw, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨hu, hv, hn, -⟩ := edgeFacts hw he
    have ha : (Graph i).Adj ⟨e.1, hu⟩ ⟨e.2.1, hv⟩ :=
      ⟨fun h => hn (congrArg Fin.val h), Or.inl (List.mem_map.mpr ⟨e, he, rfl⟩)⟩
    have h := hdir _ _ ha
    have h₁ := hc e.1 e.2.1
    have h₂ := hc e.2.1 e.1
    simp only [legal, amount_certificate i hc, F, hu, hv, dite_true, capacity, lowerBound,
      record_symm i e.2.1 e.1, record_of_mem hw he, Option.map_some, Option.getD_some,
      le_max_iff] at h h₁ h₂ ⊢
    exact ⟨h.1, h.2, h₁, h₂⟩
  · intro d h
    obtain ⟨hu, hv⟩ := incident_bounds hw (hd d h)
    exact ⟨hd d h, hb ⟨_, hu⟩, hb ⟨_, hv⟩⟩
  · rw [← (hr ⟨_, ht⟩).1, ← (hr ⟨_, ht⟩).2]
    exact_mod_cast le_sub_iff_add_le.mp hval

private def weight (e : Edge) := e.1.size + e.2.1.size + e.2.2.2.size

private theorem weight_le (b : Bits) (e : Edge) (h : bitDecode b = some e) :
    weight e ≤ b.length := by
  have hs (a : Bits) (n : ℕ) (ha : bitDecode a = some n) : n.size ≤ a.length + 1 := by
    rw [← Option.some.inj (show some (decodeNat a) = some n from ha),
      ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le a
  obtain ⟨u, v, l, c⟩ := e
  obtain ⟨a, r, rfl, ha, hr⟩ := decoded_pair_parts h
  obtain ⟨b, t, rfl, hb, ht⟩ := decoded_pair_parts hr
  obtain ⟨p, q, rfl, -, hq⟩ := decoded_pair_parts ht
  have := hs a u ha
  have := hs b v hb
  have := hs q c hq
  simp only [weight, List.length_append, length_delimit]
  omega

private theorem short {x : Bits} {i : Input} (hx : bitDecode x = some i) (hw : WellFormed i)
    {F : ℕ → ℕ → ℕ} (hc : ∀ u v, F u v ≤ capacity i u v) :
    (bitEncode (certificate i F)).length ≤ 18 * x.length := by
  let cost (p : ℕ × ℕ) := 4 * p.1.size + 4 * p.2.size + 2 * (F p.1 p.2).size + 5
  have hcost (ps : List (ℕ × ℕ)) :
      (bitEncode (ps.map fun p => (p.1, p.2, F p.1 p.2))).length = (ps.map cost).sum := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      change (delimit (delimit (bitEncode p.1) ++
          (delimit (bitEncode p.2) ++ bitEncode (F p.1 p.2))) ++
        bitEncode (ps.map fun p => (p.1, p.2, F p.1 p.2))).length = _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode, ih,
        List.map_cons, List.sum_cons, cost]
      omega
  obtain ⟨a, r, rfl, -, hr⟩ := decoded_pair_parts (a := i.1) (b := i.2) hx
  obtain ⟨b, t, rfl, hb, -⟩ := decoded_pair_parts (a := i.2.1) (b := i.2.2) hr
  have hsum := sum_le_of_decode weight weight_le hb
  have hlen := decoded_list_length_le hb
  have hbound : (i.2.1.map fun e => 4 * weight e + 5).sum ≤ 9 * b.length := by
    rw [List.sum_map_add, List.sum_map_mul_left]
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  have h₁ : ((endpoints i).map cost).sum ≤ 9 * b.length := by
    rw [endpoints, List.map_map]
    refine le_trans (List.sum_le_sum fun e he => ?_) hbound
    have h := Nat.size_le_size (hc e.1 e.2.1)
    simp only [capacity, record_of_mem hw he, Option.map_some, Option.getD_some,
      Function.comp_apply, cost, weight] at h ⊢
    omega
  have h₂ : (((endpoints i).map Prod.swap).map cost).sum ≤ 9 * b.length := by
    rw [endpoints, List.map_map, List.map_map]
    refine le_trans (List.sum_le_sum fun e he => ?_) hbound
    have h := Nat.size_le_size (hc e.2.1 e.1)
    simp only [capacity, record_symm i e.2.1 e.1, record_of_mem hw he, Option.map_some,
      Option.getD_some, Function.comp_apply, Prod.swap_prod_mk, cost, weight] at h ⊢
    omega
  rw [certificate, hcost, arcs]
  refine le_trans ((List.dedup_sublist _).map cost |>.sum_le_sum fun _ _ => Nat.zero_le _) ?_
  rw [List.map_append, List.sum_append, List.length_append, List.length_append, length_delimit b]
  omega

/-! ### Reading the check on arbitrary encodings -/

private abbrev fst := firstFrame
private abbrev snd := afterFrame
private def second (x : Bits) := fst (snd x)
private def rest (x : Bits) := snd (snd x)
private def third (x : Bits) := fst (rest x)
private def last (x : Bits) := snd (rest x)
private def eqB (a b : Bits) := decide (decodeNat a = decodeNat b)
private def ltB (a b : Bits) := decide (decodeNat a < decodeNat b)
private def leB (a b : Bits) := !ltB b a

private def matchPair (p d : Bits) := eqB (fst d) (fst p) && eqB (second d) (snd p)

private def tally (es u v : Bits) :=
  total (fun p e => if matchPair p e then [true] else []) (pack u v) es []

private def sent (w u v : Bits) :=
  total (fun p d => if matchPair p d then rest d else []) (pack u v) w []

private def received (w v : Bits) :=
  total (fun a d => if eqB (second d) a then rest d else []) v w []

private def paid (w v seed : Bits) :=
  total (fun a d => if eqB (fst d) a then rest d else []) v w seed

private def validEdge (x e : Bits) :=
  let u := fst e
  let v := second e
  ltB u (fst x) && ltB v (fst x) && !eqB u v &&
    eqB (tally (second x) u v) [true] && eqB (tally (second x) v u) [] &&
    ltB [] (last e) && leB (third e) (last e)

private def valid (x : Bits) :=
  allF validEdge x (second x) && ltB (third x) (fst x) && ltB (fst (last x)) (fst x) &&
    ltB [] (snd (last x))

private def testEdge (w e : Bits) :=
  let a := sent w (fst e) (second e)
  let b := sent w (second e) (fst e)
  (eqB a [] || eqB b []) && (leB (third e) a || leB (third e) b) &&
    leB a (last e) && leB b (last e)

private def testBalance (x w v : Bits) :=
  eqB v (third x) || eqB v (fst (last x)) || eqB (received w v) (paid w v [])

private def testTransfer (q d : Bits) :=
  let x := fst q
  let w := snd q
  let u := fst d
  let v := second d
  (ltB [] (tally (second x) u v) || ltB [] (tally (second x) v u)) &&
    testBalance x w u && testBalance x w v

private def check (x w : Bits) :=
  valid x && allF testEdge w (second x) && allF testTransfer (pack x w) w &&
    leB (paid w (fst (last x)) (snd (last x))) (received w (fst (last x)))

private def verify (q : Bits × Bits) :=
  (bitDecode (α := Input) q.1).isSome && (bitDecode (α := List Transfer) q.2).isSome &&
    check q.1 q.2

private theorem transfer_fields {w : Bits} {d : Transfer} (h : bitDecode w = some d) :
    decodeNat (fst w) = d.1 ∧ decodeNat (second w) = d.2.1 ∧ decodeNat (rest w) = d.2.2 := by
  obtain ⟨u, v, a⟩ := d
  obtain ⟨hu, h'⟩ := decode_pair_fields h
  obtain ⟨hv, ha⟩ := decode_pair_fields h'
  exact ⟨Option.some.inj hu, Option.some.inj hv, Option.some.inj ha⟩

private theorem edge_fields {w : Bits} {e : Edge} (h : bitDecode w = some e) :
    decodeNat (fst w) = e.1 ∧ decodeNat (second w) = e.2.1 ∧
      decodeNat (third w) = e.2.2.1 ∧ decodeNat (last w) = e.2.2.2 := by
  obtain ⟨u, v, l, c⟩ := e
  obtain ⟨hu, h'⟩ := decode_pair_fields h
  obtain ⟨hv, h''⟩ := decode_pair_fields h'
  obtain ⟨hl, hc⟩ := decode_pair_fields h''
  exact ⟨Option.some.inj hu, Option.some.inj hv, Option.some.inj hl, Option.some.inj hc⟩

private theorem input_fields {x : Bits} {i : Input} (h : bitDecode x = some i) :
    decodeNat (fst x) = i.1 ∧ bitDecode (second x) = some i.2.1 ∧
      decodeNat (third x) = i.2.2.1 ∧ decodeNat (fst (last x)) = i.2.2.2.1 ∧
      decodeNat (snd (last x)) = i.2.2.2.2 := by
  obtain ⟨n, E, s, t, r⟩ := i
  obtain ⟨hn, h'⟩ := decode_pair_fields h
  obtain ⟨hE, h''⟩ := decode_pair_fields h'
  obtain ⟨hs, h'''⟩ := decode_pair_fields h''
  obtain ⟨ht, hr⟩ := decode_pair_fields h'''
  exact ⟨Option.some.inj hn, hE, Option.some.inj hs, Option.some.inj ht, Option.some.inj hr⟩

private theorem zeroBits : decodeNat [] = 0 := rfl
private theorem oneBit : decodeNat [true] = 1 := rfl

private theorem tally_eq {x : Bits} {i : Input} (hx : bitDecode x = some i) (u v : Bits) :
    decodeNat (tally (second x) u v) = (endpoints i).count (decodeNat u, decodeNat v) := by
  let f (e : Edge) := if e.1 = decodeNat u ∧ e.2.1 = decodeNat v then 1 else 0
  have hc (es : List Edge) : (es.map f).sum =
      (es.map fun e => (e.1, e.2.1)).count (decodeNat u, decodeNat v) := by
    induction es with
    | nil => rfl
    | cons e es ih => simp [f, List.count_cons, ih, Nat.add_comm]
  rw [endpoints, ← hc, tally, ← Nat.zero_add (i.2.1.map f).sum]
  refine total_decode (input_fields hx).2.1 (seed := []) (f := f) ?_
  intro b e h
  obtain ⟨h₁, h₂, -⟩ := edge_fields h
  simp only [matchPair, pack, eqB, show fst (delimit u ++ v) = u from firstFrame_delimit _ _,
    show snd (delimit u ++ v) = v from afterFrame_delimit _ _, Bool.and_eq_true,
    decide_eq_true_eq, h₁, h₂, f]
  split <;> rfl

private theorem sent_eq {w : Bits} {C : List Transfer} (hw : bitDecode w = some C) (u v : Bits) :
    decodeNat (sent w u v) = amount C (decodeNat u) (decodeNat v) := by
  rw [sent, ← Nat.zero_add (amount C _ _), amount]
  refine total_decode hw (seed := []) ?_
  intro b d h
  obtain ⟨h₁, h₂, h₃⟩ := transfer_fields h
  simp only [matchPair, pack, eqB, show fst (delimit u ++ v) = u from firstFrame_delimit _ _,
    show snd (delimit u ++ v) = v from afterFrame_delimit _ _, Bool.and_eq_true,
    decide_eq_true_eq, h₁, h₂]
  split <;> simp only [h₃, zeroBits]

private theorem received_eq {w : Bits} {C : List Transfer} (hw : bitDecode w = some C) (v : Bits) :
    decodeNat (received w v) = incoming C (decodeNat v) := by
  rw [received, ← Nat.zero_add (incoming C _), incoming]
  refine total_decode hw (seed := []) ?_
  intro b d h
  obtain ⟨-, h₂, h₃⟩ := transfer_fields h
  simp only [eqB, decide_eq_true_eq, h₂]
  split <;> simp only [h₃, zeroBits]

private theorem paid_eq {w : Bits} {C : List Transfer} (hw : bitDecode w = some C) (v r : Bits) :
    decodeNat (paid w v r) = decodeNat r + outgoing C (decodeNat v) := by
  refine total_decode hw ?_
  intro b d h
  obtain ⟨h₁, -, h₃⟩ := transfer_fields h
  simp only [eqB, decide_eq_true_eq, h₁]
  split <;> simp only [h₃, zeroBits]

private theorem every_iff {α : Type} [BitstringEncoding α] {bs : Bits} {as : List α}
    (h : bitDecode bs = some as) {P : Bits → Bits → Bool} {c : Bits} {Q : α → Prop}
    (he : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c bs = true ↔ ∀ a ∈ as, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) h (fun b a ha =>
    Bool.eq_iff_iff.mpr ((he b a ha).trans decide_eq_true_iff.symm))]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem valid_iff {x : Bits} {i : Input} (hx : bitDecode x = some i) :
    valid x = true ↔ WellFormed i := by
  obtain ⟨hn, he, hs, ht, hr⟩ := input_fields hx
  have hedges : allF validEdge x (second x) = true ↔ ∀ e ∈ i.2.1,
      e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧
      (endpoints i).count (e.1, e.2.1) = 1 ∧ (e.2.1, e.1) ∉ endpoints i ∧
      0 < e.2.2.2 ∧ e.2.2.1 ≤ e.2.2.2 := by
    refine every_iff he fun b e h => ?_
    obtain ⟨hu, hv, hl, hc⟩ := edge_fields h
    simp only [validEdge, eqB, leB, ltB, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, tally_eq hx, hu, hv, hl, hc, hn, oneBit,
      zeroBits, List.count_eq_zero, not_lt, and_assoc, ne_eq]
  simp only [valid, ltB, Bool.and_eq_true, decide_eq_true_eq, hedges, hn, hs, ht, hr, zeroBits]
  constructor
  · rintro ⟨⟨⟨h, hs⟩, ht⟩, hr⟩
    refine ⟨⟨List.nodup_iff_count_eq_one.mpr ?_, ?_⟩, fun e he => (h e he).2.2.2.2.2, hs, ht, hr⟩
    · intro p hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      exact (h e he).2.2.2.1
    · intro p hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hu, hv, hn, -, hrev, -⟩ := h e he
      exact ⟨hu, hv, hn, hrev⟩
  · intro h
    refine ⟨⟨⟨?_, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2⟩
    intro e he
    obtain ⟨hu, hv, hn, hrev⟩ := edgeFacts h he
    exact ⟨hu, hv, hn, List.count_eq_one_of_mem h.1.1 (List.mem_map.mpr ⟨e, he, rfl⟩),
      hrev, h.2.1 e he⟩

private theorem check_iff {x w : Bits} {i : Input} {C : List Transfer}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : check x w = true ↔ passes i C := by
  obtain ⟨-, he, hs, ht, hr⟩ := input_fields hx
  have h₁ : allF testEdge w (second x) = true ↔ ∀ e ∈ i.2.1, legal C e := by
    refine every_iff he fun b e h => ?_
    obtain ⟨hu, hv, hl, hc⟩ := edge_fields h
    simp only [testEdge, eqB, leB, ltB, sent_eq hw, hu, hv, hl, hc, zeroBits, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt, and_assoc, legal]
  have h₂ : allF testTransfer (pack x w) w = true ↔ ∀ d ∈ C,
      incident i d.1 d.2.1 ∧ balanced i C d.1 ∧ balanced i C d.2.1 := by
    refine every_iff hw fun b d h => ?_
    obtain ⟨hu, hv, -⟩ := transfer_fields h
    simp only [testTransfer, show fst (pack x w) = x from firstFrame_delimit _ _,
      show snd (pack x w) = w from afterFrame_delimit _ _, testBalance, ltB, eqB, tally_eq hx,
      received_eq hw, paid_eq hw, zeroBits, Nat.zero_add, hu, hv, hs, ht, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, List.count_pos_iff, incident, balanced,
      and_assoc, or_assoc]
  simp only [check, Bool.and_eq_true, valid_iff hx, h₁, h₂, leB, ltB, paid_eq hw, received_eq hw,
    ht, hr, Bool.not_eq_true', decide_eq_false_iff_not, not_lt, passes, and_assoc]

/-! ### Polynomial running time on all bit strings -/

private theorem polySecond : IsPolyTime second := polyAfterFrame.comp polyFirstFrame
private theorem polyRest : IsPolyTime rest := polyAfterFrame.comp polyAfterFrame
private theorem polyThird : IsPolyTime third := polyRest.comp polyFirstFrame
private theorem polyLast : IsPolyTime last := polyRest.comp polyAfterFrame

private theorem polyMatch : IsPolyTime fun s => matchPair (fst s) (snd s) :=
  combine Bool.and
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyFirstFrame.comp polyFirstFrame))
    (polyNatEq (polyAfterFrame.comp polySecond) (polyFirstFrame.comp polyAfterFrame))

private theorem polyTally {E U V : Bits → Bits} (he : IsPolyTime E) (hu : IsPolyTime U)
    (hv : IsPolyTime V) : IsPolyTime fun s => tally (E s) (U s) (V s) := by
  unfold tally
  refine polyTotal ?_ ?_ (polyPack hu hv) he (polyConst [])
  · exact polyIte polyMatch (polyConst [true]) (polyConst [])
  intro c x
  split <;> simp

private theorem rest_size (x : Bits) : (rest x).length ≤ x.length :=
  (length_afterFrame_le _).trans (length_afterFrame_le _)

private theorem polySent {W U V : Bits → Bits} (hw : IsPolyTime W) (hu : IsPolyTime U)
    (hv : IsPolyTime V) : IsPolyTime fun s => sent (W s) (U s) (V s) := by
  unfold sent
  refine polyTotal ?_ ?_ (polyPack hu hv) hw (polyConst [])
  · exact polyIte polyMatch (polyAfterFrame.comp polyRest) (polyConst [])
  intro c x
  split
  · exact (rest_size x).trans (Nat.le_succ _)
  · exact Nat.zero_le _

private theorem polyReceived {W V : Bits → Bits} (hw : IsPolyTime W) (hv : IsPolyTime V) :
    IsPolyTime fun s => received (W s) (V s) := by
  unfold received
  refine polyTotal ?_ ?_ hv hw (polyConst [])
  · exact polyIte (polyNatEq (polyAfterFrame.comp polySecond) polyFirstFrame)
      (polyAfterFrame.comp polyRest) (polyConst [])
  intro c x
  split
  · exact (rest_size x).trans (Nat.le_succ _)
  · exact Nat.zero_le _

private theorem polyPaid {W V R : Bits → Bits} (hw : IsPolyTime W) (hv : IsPolyTime V)
    (hr : IsPolyTime R) : IsPolyTime fun s => paid (W s) (V s) (R s) := by
  unfold paid
  refine polyTotal ?_ ?_ hv hw hr
  · exact polyIte (polyNatEq (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)
      (polyAfterFrame.comp polyRest) (polyConst [])
  intro c x
  split
  · exact (rest_size x).trans (Nat.le_succ _)
  · exact Nat.zero_le _

private theorem polyLe {A B : Bits → Bits} (ha : IsPolyTime A) (hb : IsPolyTime B) :
    IsPolyTime fun s => leB (A s) (B s) := polyNotB (polyNatLt hb ha)

private theorem polyValidEdge : IsPolyTime fun s => validEdge (fst s) (snd s) := by
  have hn := polyFirstFrame.comp polyFirstFrame
  have he := polyFirstFrame.comp polySecond
  have hu := polyAfterFrame.comp polyFirstFrame
  have hv := polyAfterFrame.comp polySecond
  have hc := polyAfterFrame.comp polyLast
  have ha := combine Bool.and (combine Bool.and (polyNatLt hu hn) (polyNatLt hv hn))
    (polyNotB (polyNatEq hu hv))
  have hb := combine Bool.and (combine Bool.and ha (polyNatEq (polyTally he hu hv)
    (polyConst [true]))) (polyNatEq (polyTally he hv hu) (polyConst []))
  exact combine Bool.and (combine Bool.and hb (polyNatLt (polyConst []) hc))
    (polyLe (polyAfterFrame.comp polyThird) hc)

private theorem polyValid {X : Bits → Bits} (hx : IsPolyTime X) :
    IsPolyTime fun s => valid (X s) := by
  have hn := hx.comp polyFirstFrame
  have he := polyAllF (P := validEdge) polyValidEdge hx (hx.comp polySecond)
  exact combine Bool.and (combine Bool.and (combine Bool.and he (polyNatLt (hx.comp polyThird) hn))
    (polyNatLt ((hx.comp polyLast).comp polyFirstFrame) hn))
    (polyNatLt (polyConst []) ((hx.comp polyLast).comp polyAfterFrame))

private theorem polyTestEdge : IsPolyTime fun s => testEdge (fst s) (snd s) := by
  have hu := polyAfterFrame.comp polyFirstFrame
  have hv := polyAfterFrame.comp polySecond
  have hl := polyAfterFrame.comp polyThird
  have hc := polyAfterFrame.comp polyLast
  have ha := polySent polyFirstFrame hu hv
  have hb := polySent polyFirstFrame hv hu
  have hd := combine Bool.or (polyNatEq ha (polyConst [])) (polyNatEq hb (polyConst []))
  have hm := combine Bool.or (polyLe hl ha) (polyLe hl hb)
  exact combine Bool.and (combine Bool.and (combine Bool.and hd hm) (polyLe ha hc)) (polyLe hb hc)

private theorem polyBalance {X W V : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W)
    (hv : IsPolyTime V) : IsPolyTime fun s => testBalance (X s) (W s) (V s) :=
  combine Bool.or (combine Bool.or (polyNatEq hv (hx.comp polyThird))
    (polyNatEq hv ((hx.comp polyLast).comp polyFirstFrame)))
    (polyNatEq (polyReceived hw hv) (polyPaid hw hv (polyConst [])))

private theorem polyTransfer : IsPolyTime fun s => testTransfer (fst s) (snd s) := by
  have hx := polyFirstFrame.comp polyFirstFrame
  have hw := polyFirstFrame.comp polyAfterFrame
  have he := hx.comp polySecond
  have hu := polyAfterFrame.comp polyFirstFrame
  have hv := polyAfterFrame.comp polySecond
  have hi := combine Bool.or (polyNatLt (polyConst []) (polyTally he hu hv))
    (polyNatLt (polyConst []) (polyTally he hv hu))
  exact combine Bool.and (combine Bool.and hi (polyBalance hx hw hu)) (polyBalance hx hw hv)

private theorem polyCheck {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => check (X s) (W s) := by
  have ht := (hx.comp polyLast).comp polyFirstFrame
  have hr := (hx.comp polyLast).comp polyAfterFrame
  have he := polyAllF (P := testEdge) polyTestEdge hw (hx.comp polySecond)
  have hd := polyAllF (P := testTransfer) polyTransfer (polyPack hx hw) hw
  exact combine Bool.and (combine Bool.and (combine Bool.and (polyValid hx) he) hd)
    (polyLe (polyPaid hw ht hr) (polyReceived hw ht))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have h₃ : PolyDecodable Transfer := polyDecodable_prod hn (polyDecodable_prod hn hn)
  have h₄ : PolyDecodable Edge := polyDecodable_prod hn h₃
  have hi : PolyDecodable Input :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list h₄) h₃)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (polyDecodable_list h₃ _ hw))
    (polyCheck hx hw)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **UNDIRECTED FLOW WITH LOWER BOUNDS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem undirectedFlowWithLowerBounds_mem_NP :
    undirectedFlowWithLowerBoundsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 18 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [undirectedFlowWithLowerBoundsDec, hx, verify]
  | some i =>
    simp only [undirectedFlowWithLowerBoundsDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨F, hc, hp⟩ := complete hw hf
      refine ⟨bitEncode (certificate i F), ?_, ?_⟩
      · simpa using short hx hw hc
      · simp [verify, hx, (check_iff hx (bitDecode_bitEncode (certificate i F))).mpr hp]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hv.1.2
      have hp := (check_iff hx hC).mp hv.2
      exact ⟨hp.1, sound hp⟩

end MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBounds
