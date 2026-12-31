/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UndirectedFlowWithLowerBoundsDefs
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# Undirected flow with lower bounds belongs to NP

A certificate lists directed transfers `(u, v, amount)`. We sum all entries for a given
ordered pair, so repetitions cannot defeat a capacity or direction check. We also sum by
head or tail to verify conservation at the endpoints of the listed edges and net inflow
at the sink. Isolated vertices need no certificate, even when the binary vertex count is
exponential in the input length.

The verifier checks the decoded instance and transfers. For a well-formed instance with a
feasible flow, `complete` constructs a list with one transfer per oriented edge. Its encoding
is no longer than the canonical instance encoding.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBounds

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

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

open Cslib.Complexity.PolyTimeKit in
private theorem short {i : Input} (hw : WellFormed i)
    {F : ℕ → ℕ → ℕ} (hc : ∀ u v, F u v ≤ capacity i u v) :
    (bitEncode (certificate i F)).length ≤ (bitEncode i).length := by
  let send (p : ℕ × ℕ) := (p.1, p.2, F p.1 p.2)
  -- Each orientation fits in the edge record: the amount takes at most the capacity's bits.
  have both (es : List Edge) (hs : es ⊆ i.2.1) :
      (bitEncode (es.map fun e => send (e.1, e.2.1))).length +
      (bitEncode (es.map fun e => send (e.2.1, e.1))).length ≤ 2 * (bitEncode es).length := by
    induction es with
    | nil => simp [PolyRaw.encode_nil]
    | cons e es ih =>
      have he := hs List.mem_cons_self
      have ha := Nat.size_le_size (hc e.1 e.2.1)
      have hb := Nat.size_le_size (hc e.2.1 e.1)
      simp only [capacity, record_symm i e.2.1 e.1, record_of_mem hw he, Option.map_some,
        Option.getD_some] at ha hb
      have ht := ih (fun _ h => hs (List.mem_cons_of_mem _ h))
      simp only [List.map_cons, length_bitEncode_cons, send, length_bitEncode_prod,
        BinaryNatEncoding.length_bitEncode] at ht ⊢
      omega
  unfold certificate arcs
  refine (length_bitEncode_sublist ((List.dedup_sublist _).map send)).trans ?_
  rw [List.map_append, PolyRaw.encode_append, List.length_append]
  simp only [endpoints, List.map_map, Function.comp_def, Prod.swap_prod_mk]
  refine (both i.2.1 (List.Subset.refl _)).trans ?_
  rw [length_bitEncode_prod i, length_bitEncode_prod i.2]
  omega

/-! ### Polynomial-time verification on decoded data -/

private def check (z : Input × List Transfer) : Bool :=
  @decide (passes z.1 z.2) (by unfold passes WellFormed legal incident balanced; infer_instance)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  have nd (l : List (ℕ × ℕ)) : decide l.Nodup = decide (l.dedup = l) := by
    simp [List.dedup_eq_self]
  unfold check
  dsimp +instances only [passes, WellFormed, legal, incident, balanced, amount, incoming,
    outgoing, endpoints, ne_eq]
  simp only [Bool.decide_and, Bool.decide_or, List.decide_forall_mem, decide_not, nd]
  fun_prop

/-- **UNDIRECTED FLOW WITH LOWER BOUNDS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem undirectedFlowWithLowerBounds_mem_NP :
    undirectedFlowWithLowerBoundsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ct : PolyCanonical Transfer := polyCanonical_prod cn (polyCanonical_prod cn cn)
  have dt : PolyDecodable Transfer := polyDecodable_prod dn (polyDecodable_prod dn dn)
  have ci : PolyCanonical Input :=
    polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn ct)) ct)
  have di : PolyDecodable Input :=
    polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dt)) dt)
  refine mem_NP_of_polyRaw ci di (polyCanonical_list ct) (polyDecodable_list dt)
    (P := fun i => WellFormed i ∧ UndirectedFlowWithLowerBoundsFeasible i)
    ?_ polyCheck ?_ Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := Input) x <;> simp [undirectedFlowWithLowerBoundsDec, hx]
  · intro i C h
    simp only [check, decide_eq_true_eq] at h
    exact ⟨h.1, sound h⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨F, hc, hp⟩ := complete hw hf
    exact ⟨certificate i F, by simpa only [check, decide_eq_true_eq] using hp,
      by simpa using short hw hc⟩

end MetaMathlibExt.Complexity.NPComplete.UndirectedFlowWithLowerBounds
