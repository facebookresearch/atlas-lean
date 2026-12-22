/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoP3sDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# PARTITION INTO PATHS OF LENGTH 2 belongs to NP

The certificate gives a GRAPH COLORING witness for `(n, E, n)` to check well-formedness,
an increasing list of all `n` vertices, and a list of ordered triples. Each triple must trace
an undirected path. Checking coverage and counting three slots per triple then suffices:
there is no room for repeats. Neither list is generated from the binary vertex count.
On a yes-instance every vertex is an endpoint of an input edge, so even the vertex list is
short. The verifier scans the raw frames and compares decoded numbers, not their spellings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MaximumLeafSpanningTree (ascending ascending_iff mem_of_pairwise length_encode_list_le
  gcInst natLtRaw natLtRaw_eq)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Certificate := List (ℕ × ℕ) × List ℕ × List Triple

private def vertices (t : Triple) := [t.1, t.2.1, t.2.2]

private def linked (es : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  es.any fun e => decide (e = (x, y)) || decide (e = (y, x))

private theorem linked_iff {es : List (ℕ × ℕ)} {x y : ℕ} :
    linked es x y = true ↔ (x, y) ∈ es ∨ (y, x) ∈ es := by
  simp only [linked, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, rfl | rfl⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨_, h, Or.inl rfl⟩
    · exact ⟨_, h, Or.inr rfl⟩

private def traces (es : List (ℕ × ℕ)) (t : Triple) : Bool :=
  !decide (t.1 = t.2.2) && linked es t.1 t.2.1 && linked es t.2.1 t.2.2

private def covers (ts : List Triple) (v : ℕ) : Bool :=
  ts.any fun t => decide (v = t.1) || decide (v = t.2.1) || decide (v = t.2.2)

private theorem covers_iff {ts : List Triple} {v : ℕ} :
    covers ts v = true ↔ v ∈ ts.flatMap vertices := by
  simp [covers, List.mem_flatMap, vertices, or_assoc]

private def check (i : PartitionIntoP3sInstance) (c : Certificate) : Bool :=
  GraphColoring.Verification.ok i.1 i.1 i.2 c.1 && decide (c.2.1.length = i.1) &&
    (decide (i.1 = 0) || ascending id c.2.1 i.1) &&
    decide (3 * c.2.2.length = i.1) && c.2.1.all (covers c.2.2) && c.2.2.all (traces i.2)

private theorem slots (ts : List Triple) : (ts.flatMap vertices).length = 3 * ts.length := by
  simp [List.length_flatMap, vertices, Nat.mul_comm]

/-! ### Passing triples give a partition -/

private theorem endpoints {n x y : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    (h : linked es x y = true) : x < n ∧ y < n ∧ x ≠ y := by
  rcases linked_iff.mp h with h | h
  · obtain ⟨hx, hy, hne, -⟩ := hw.2 _ h
    exact ⟨hx, hy, hne⟩
  · obtain ⟨hy, hx, hne, -⟩ := hw.2 _ h
    exact ⟨hx, hy, Ne.symm hne⟩

private theorem unpack {n : ℕ} {es : List (ℕ × ℕ)} (hw : WellFormed (n, es))
    {ts : List Triple} (ht : ∀ t ∈ ts, traces es t = true) :
    ∃ us : List (List (Fin n)), us.flatten.map Fin.val = ts.flatMap vertices ∧
      (∀ u ∈ us, u.length = 3 ∧ u.Nodup) ∧
      ∀ u ∈ us, ∃ x ∈ u, ∃ y ∈ u, ∃ z ∈ u, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
        (Graph (n, es)).Adj x y ∧ (Graph (n, es)).Adj y z := by
  induction ts with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons t ts ih =>
    obtain ⟨us, hu, hd, hp⟩ := ih fun a ha => ht a (List.mem_cons_of_mem _ ha)
    obtain ⟨a, b, c⟩ := t
    have h := ht _ List.mem_cons_self
    simp only [traces, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨hac, hab⟩, hbc⟩ := h
    obtain ⟨ha, hb, hab'⟩ := endpoints hw hab
    obtain ⟨-, hc, hbc'⟩ := endpoints hw hbc
    let x : Fin n := ⟨a, ha⟩
    let y : Fin n := ⟨b, hb⟩
    let z : Fin n := ⟨c, hc⟩
    have hxy : x ≠ y := fun he => hab' (congrArg Fin.val he)
    have hyz : y ≠ z := fun he => hbc' (congrArg Fin.val he)
    have hxz : x ≠ z := fun he => hac (congrArg Fin.val he)
    refine ⟨[x, y, z] :: us, ?_, ?_, ?_⟩
    · rw [List.flatten_cons, List.map_append, hu]; rfl
    · intro u hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · simp [hxy, hyz, hxz]
      · exact hd _ hm
    · intro u hmem
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact ⟨x, by simp, y, by simp, z, by simp, hxy, hyz, hxz,
          ⟨hxy, linked_iff.mp hab⟩, ⟨hyz, linked_iff.mp hbc⟩⟩
      · exact hp _ hm

private theorem sound {n : ℕ} {es : List (ℕ × ℕ)} {c : Certificate}
    (h : check (n, es) c = true) : WellFormed (n, es) ∧ PartitionIntoP3sFeasible (n, es) := by
  obtain ⟨cs, vs, ts⟩ := c
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    covers_iff] at h
  obtain ⟨⟨⟨⟨⟨hg, hv⟩, hs⟩, hl⟩, hcov⟩, ht⟩ := h
  have hw : WellFormed (n, es) := (GraphColoring.Verification.sound hg).1
  obtain ⟨us, hu, hd, hp⟩ := unpack hw ht
  refine ⟨hw, us, ?_, hd, hp⟩
  apply (List.map_perm_map_iff Fin.val_injective).mp
  rw [hu]
  symm
  refine (List.subperm_of_subset ((List.nodup_finRange n).map Fin.val_injective)
    ?_).perm_of_length_le (by rw [slots, hl, List.length_map, List.length_finRange])
  intro v hm
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hm
  apply hcov
  rcases hs with h0 | ha
  · exact absurd w.isLt (by simp [h0])
  · have hinc : vs.Pairwise (· < ·) := by simpa using (ascending_iff.mp ha).2.1
    exact mem_of_pairwise hinc (ascending_iff.mp ha).2.2 hv w.isLt

/-! ### Orienting each path and bounding the witness -/

private theorem orient {n : ℕ} {es : List (ℕ × ℕ)} {us : List (List (Fin n))}
    (hd : ∀ u ∈ us, u.length = 3 ∧ u.Nodup)
    (hp : ∀ u ∈ us, ∃ x ∈ u, ∃ y ∈ u, ∃ z ∈ u, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      (Graph (n, es)).Adj x y ∧ (Graph (n, es)).Adj y z) :
    ∃ ts : List Triple, (ts.flatMap vertices).Perm (us.flatten.map Fin.val) ∧
      ∀ t ∈ ts, traces es t = true := by
  induction us with
  | nil => exact ⟨[], .refl _, by simp⟩
  | cons u us ih =>
    obtain ⟨ts, ht, hvalid⟩ := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
      (fun a ha => hp a (List.mem_cons_of_mem _ ha))
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, ha, hb⟩ := hp u List.mem_cons_self
    have he : [x, y, z].Perm u := by
      refine (List.subperm_of_subset (by simp [hxy, hxz, hyz]) ?_).perm_of_length_le ?_
      · simp [List.cons_subset, hx, hy, hz]
      · simp [(hd u List.mem_cons_self).1]
    refine ⟨(x.val, y.val, z.val) :: ts, ?_, ?_⟩
    · rw [List.flatten_cons, List.map_append]
      exact (he.map Fin.val).append ht
    · intro t hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp only [traces, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
          linked_iff]
        exact ⟨⟨fun h => hxz (Fin.ext h), ha.2⟩, hb.2⟩
      · exact hvalid _ hm

private theorem vertex_bound {es : List (ℕ × ℕ)} {ts : List Triple}
    (ht : ∀ t ∈ ts, traces es t = true) {n : ℕ}
    (hperm : (ts.flatMap vertices).Perm ((List.finRange n).map Fin.val)) : n ≤ 2 * es.length := by
  let ends := es.flatMap fun e => [e.1, e.2]
  have pair : ∀ a b, linked es a b = true → a ∈ ends ∧ b ∈ ends := by
    intro a b hab
    rcases linked_iff.mp hab with h | h
    · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
    · exact ⟨List.mem_flatMap.mpr ⟨_, h, by simp⟩, List.mem_flatMap.mpr ⟨_, h, by simp⟩⟩
  have hsub : ts.flatMap vertices ⊆ ends := by
    intro v hv
    obtain ⟨t, hm, hv⟩ := List.mem_flatMap.mp hv
    have h := ht _ hm
    simp only [traces, Bool.and_eq_true] at h
    simp only [vertices, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact (pair _ _ h.1.2).1
    · exact (pair _ _ h.1.2).2
    · exact (pair _ _ h.2).2
  have h := (List.subperm_of_subset (hperm.nodup_iff.mpr
    ((List.nodup_finRange n).map Fin.val_injective)) hsub).length_le
  rw [hperm.length_eq] at h
  simpa [ends, List.length_flatMap, Nat.mul_comm] using h

private theorem complete {x : List Bool} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some (n, es)) (hw : WellFormed (n, es))
    (hf : PartitionIntoP3sFeasible (n, es)) :
    ∃ c : Certificate, check (n, es) c = true ∧
      (bitEncode c).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨us, hu, hd, hp⟩ := hf
  obtain ⟨ts, ht, hv⟩ := orient hd hp
  have perm := ht.trans (hu.map Fin.val)
  have hn := vertex_bound hv perm
  have hl : 3 * ts.length = n := by simpa only [slots, List.length_map, List.length_finRange]
    using perm.length_eq
  have hcol : GraphColoring.GraphColoringFeasible (n, es, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n es).colorable_of_fintype
  obtain ⟨cs, hc, hlen, hb⟩ := GraphColoring.Verification.complete hw hcol
  refine ⟨(cs, List.range n, ts), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      covers_iff, List.length_range]
    refine ⟨⟨⟨⟨⟨hc, trivial⟩, ?_⟩, hl⟩, ?_⟩, hv⟩
    · by_cases hn0 : n = 0
      · exact Or.inl hn0
      · exact Or.inr (ascending_iff.mpr ⟨by simp [hn0], by simpa using
          (List.pairwise_lt_range (n := n)), fun _ ha => List.mem_range.mp ha⟩)
    · intro a ha
      exact perm.mem_iff.mpr (List.mem_map.mpr
        ⟨⟨a, List.mem_range.mp ha⟩, List.mem_finRange _, rfl⟩)
  · have hE := decoded_snd_list_length_le hx
    have hC := GraphColoring.Verification.witness_length_le cs _ hb
    rw [hlen] at hC
    have hV := bounded_nat_list_encode_length_le (List.range n) n (by simp)
      (fun _ ha => List.mem_range.mp ha)
    have hT : (bitEncode ts).length ≤ ts.length * (2 * (5 * n + 2) + 1) := by
      refine length_encode_list_le ts fun t hm => ?_
      have hs : ∀ v ∈ vertices t, Nat.size v ≤ n := by
        intro v hv'
        obtain ⟨w, -, rfl⟩ := List.mem_map.mp (perm.subset (List.mem_flatMap.mpr ⟨t, hm, hv'⟩))
        exact Nat.size_le.mpr (w.isLt.trans Nat.lt_two_pow_self)
      have := hs t.1 (by simp [vertices])
      have := hs t.2.1 (by simp [vertices])
      have := hs t.2.2 (by simp [vertices])
      change (delimit (bitEncode t.1) ++ bitEncode t.2).length ≤ _
      rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    change (delimit (bitEncode cs) ++
      (delimit (bitEncode (List.range n)) ++ bitEncode ts)).length ≤ _
    simp only [List.length_append, length_delimit]
    have hX : n ≤ 2 * x.length := by omega
    have hY : ts.length ≤ x.length := by omega
    nlinarith [Nat.mul_self_le_mul_self hE, Nat.mul_self_le_mul_self hX,
      Nat.mul_le_mul hY hX]

/-! ### Reading the certificate on raw strings -/

private def joinsRaw (p e : List Bool) : Bool :=
  let a := decodeNat (firstFrame e)
  let b := decodeNat (afterFrame e)
  let x := decodeNat (firstFrame p)
  let y := decodeNat (afterFrame p)
  (decide (a = x) && decide (b = y)) || (decide (a = y) && decide (b = x))

private def tracesRaw (E t : List Bool) : Bool :=
  let x := firstFrame t
  let y := firstFrame (afterFrame t)
  let z := afterFrame (afterFrame t)
  !decide (decodeNat x = decodeNat z) && anyF joinsRaw (delimit x ++ y) E &&
    anyF joinsRaw (afterFrame t) E

private def containsRaw (v t : List Bool) : Bool :=
  decide (decodeNat v = decodeNat (firstFrame t)) ||
    decide (decodeNat v = decodeNat (firstFrame (afterFrame t))) ||
    decide (decodeNat v = decodeNat (afterFrame (afterFrame t)))

private def coversRaw (T v : List Bool) := anyF containsRaw v T

private def fields (N E C V T : List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) C && frameCountEq N V &&
    (N.isEmpty || all2 natLtRaw [] V (afterFrame V ++ delimit N)) &&
    frameCountEq N (T ++ T ++ T) && allF coversRaw T V && allF tracesRaw E T

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PartitionIntoP3sInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome &&
    fields (firstFrame q.1) (afterFrame q.1) (firstFrame q.2) (firstFrame (afterFrame q.2))
      (afterFrame (afterFrame q.2))

-- The same concatenation law counts three copies of the path list and appends the sentinel.
private theorem append_frames {α : Type} [BitstringEncoding α] {x y : List Bool} {l r : List α}
    (hx : bitDecode x = some l) (hy : bitDecode y = some r) :
    bitDecode (x ++ y) = some (l ++ r) := by
  obtain ⟨xs, hxs, hxl⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨ys, hys, hyr⟩ := Option.bind_eq_some_iff.mp hy
  change (undelimitBlocks (x ++ y)).bind (List.mapM bitDecode) = _
  rw [blocks_decode_sound hxs, blocks_decode_sound hys, ← List.flatten_append,
    ← List.map_append, undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append
    (List.mapM_eq_some_iff_forall₂.mp hxl) (List.mapM_eq_some_iff_forall₂.mp hyr))

private theorem drop_frame {α : Type} [BitstringEncoding α] {x : List Bool} {l : List α}
    (hx : bitDecode x = some l) : bitDecode (afterFrame x) = some l.tail := by
  by_cases he : x = []
  · subst x
    change some ([] : List α) = some l at hx
    rw [← Option.some.inj hx]; rfl
  cases hu : undelimit x with
  | none => rw [decode_list_none_of_undelimit_none he hu] at hx; contradiction
  | some p =>
    obtain ⟨a, r⟩ := p
    rw [(Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu] at hx ⊢
    rw [decode_list_delimit] at hx
    obtain ⟨b, -, hb⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp hb
    rw [afterFrame_delimit]
    exact hbs

private theorem link_scan {E p : List Bool} {es : List (ℕ × ℕ)} {x y : ℕ}
    (he : bitDecode E = some es) (hx : decodeNat (firstFrame p) = x)
    (hy : decodeNat (afterFrame p) = y) : anyF joinsRaw p E = linked es x y := by
  refine anyF_decode he fun e a ha => ?_
  obtain ⟨hu, hv⟩ := decode_pair_fields ha
  simp only [joinsRaw, hx, hy, Option.some.inj hu, Option.some.inj hv, Prod.ext_iff,
    Bool.decide_and]

private theorem check_paths {E T : List Bool} {es : List (ℕ × ℕ)} {ts : List Triple}
    (he : bitDecode E = some es) (ht : bitDecode T = some ts) :
    allF tracesRaw E T = ts.all (traces es) := by
  refine allF_decode ht fun t a ha => ?_
  obtain ⟨hx, hp⟩ := decode_pair_fields ha
  obtain ⟨hy, hz⟩ := decode_pair_fields hp
  have hxy := link_scan (p := delimit (firstFrame t) ++ firstFrame (afterFrame t))
    (x := a.1) (y := a.2.1) he (by rw [firstFrame_delimit]; exact Option.some.inj hx)
    (by rw [afterFrame_delimit]; exact Option.some.inj hy)
  simp only [tracesRaw, traces, hxy, link_scan (p := afterFrame t) he (Option.some.inj hy)
    (Option.some.inj hz), Option.some.inj hx, Option.some.inj hz]

private theorem check_coverage {V T : List Bool} {vs : List ℕ} {ts : List Triple}
    (hv : bitDecode V = some vs) (ht : bitDecode T = some ts) :
    allF coversRaw T V = vs.all (covers ts) := by
  refine allF_decode hv fun v b hb => ?_
  refine anyF_decode ht fun t a ha => ?_
  obtain ⟨hx, hp⟩ := decode_pair_fields ha
  obtain ⟨hy, hz⟩ := decode_pair_fields hp
  simp only [containsRaw, Option.some.inj hb, Option.some.inj hx, Option.some.inj hy,
    Option.some.inj hz]

private theorem fields_eq {N E C V T : List Bool} {n : ℕ} {es cs : List (ℕ × ℕ)}
    {vs : List ℕ} {ts : List Triple} (hn : bitDecode N = some n) (he : bitDecode E = some es)
    (hc : bitDecode C = some cs) (hv : bitDecode V = some vs) (ht : bitDecode T = some ts) :
    fields N E C V T = check (n, es) (cs, vs, ts) := by
  have hg : bitDecode (α := GraphColoring.GraphColoringInstance) (gcInst N E) =
      some (n, es, n) := by
    simp only [gcInst, List.append_assoc,
      Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn, he, Option.map_some]
  have h0 : N.isEmpty = decide (n = 0) := by
    rw [← Option.some.inj hn, Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_eq,
      decodeNat_eq_zero_iff]
  have hlast : bitDecode (delimit N) = some [n] := by
    rw [← List.append_nil (delimit N), decode_list_delimit, hn]; rfl
  have hinc : all2 natLtRaw [] V (afterFrame V ++ delimit N) = ascending id vs n :=
    all2_decode hv (append_frames (drop_frame hv) hlast) fun _ _ _ _ hu hw => natLtRaw_eq [] hu hw
  have hcount := frameCountEq_decode (append_frames (append_frames ht ht) ht) N
  rw [List.length_append, List.length_append, Option.some.inj hn,
    show ts.length + ts.length + ts.length = 3 * ts.length by omega] at hcount
  simp only [fields, check, GraphColoring.Verification.gcCheck, hg, hc, h0, hinc, hcount,
    frameCountEq_decode hv, Option.some.inj hn, check_paths he ht, check_coverage hv ht]

private theorem verify_iff (x w : List Bool) : verify (x, w) = true ↔
    ∃ (i : PartitionIntoP3sInstance) (c : Certificate), bitDecode x = some i ∧
      bitDecode w = some c ∧ check i c = true := by
  cases hx : bitDecode (α := PartitionIntoP3sInstance) x with
  | none => simp [verify, hx]
  | some i =>
    cases hw : bitDecode (α := Certificate) w with
    | none => simp [verify, hw]
    | some c =>
      obtain ⟨hn, he⟩ := decode_pair_fields hx
      obtain ⟨hc, hr⟩ := decode_pair_fields hw
      obtain ⟨hv, ht⟩ := decode_pair_fields hr
      simp [verify, hx, hw, fields_eq hn he hc hv ht]

/-! ### Polynomial running time -/

private theorem polyFields {N E C V T : List Bool → List Bool} (hn : IsPolyTime N)
    (he : IsPolyTime E) (hc : IsPolyTime C) (hv : IsPolyTime V) (ht : IsPolyTime T) :
    IsPolyTime fun s => fields (N s) (E s) (C s) (V s) (T s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have x := r.comp f
  have y := (r.comp r).comp f
  have z := (r.comp r).comp r
  have joins : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq x (f.comp f)) (polyNatEq (r.comp r) (f.comp r)))
      (combine Bool.and (polyNatEq x (f.comp r)) (polyNatEq (r.comp r) (f.comp f)))
  have path : IsPolyTime fun s => tracesRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNotB (polyNatEq x z))
      (polyAnyF joins (polyPack x y) f)) (polyAnyF joins (r.comp r) f)
  have occurs : IsPolyTime fun s => containsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNatEq f x) (polyNatEq f y)) (polyNatEq f z)
  have cov : IsPolyTime fun s => coversRaw (firstFrame s) (afterFrame s) := polyAnyF occurs r f
  have lt : IsPolyTime fun s => natLtRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := polyNatLt x (r.comp r)
  have inc := polyAll2 lt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hv
    (polyAppend (hv.comp r) (hn.comp polyDelimit))
  have graph := (polyPair (polyAppend (polyAppend (hn.comp polyDelimit) (he.comp polyDelimit)) hn)
    hc).comp GraphColoring.Verification.isPolyTime_gcCheck
  have size := polyFrameCountEq hn (polyAppend (polyAppend ht ht) ht)
  have valid := combine Bool.and (combine Bool.and graph (polyFrameCountEq hn hv))
    (combine Bool.or (hn.comp polyIsEmpty) inc)
  exact combine Bool.and (combine Bool.and (combine Bool.and valid size) (polyAllF cov ht hv))
    (polyAllF path he ht)

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have input := polyFirstFrame.comp unframe
  have witness := polyAfterFrame.comp unframe
  have edges := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst : PolyDecodable PartitionIntoP3sInstance := polyDecodable_prod polyDecodable_nat edges
  have triples : PolyDecodable (List Triple) := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have cert : PolyDecodable Certificate := polyDecodable_prod edges
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) triples)
  have rest := witness.comp polyAfterFrame
  have tests := polyFields (input.comp polyFirstFrame) (input.comp polyAfterFrame)
    (witness.comp polyFirstFrame) (rest.comp polyFirstFrame) (rest.comp polyAfterFrame)
  have h := combine Bool.and (combine Bool.and (inst _ input) (cert _ witness)) tests
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

/-- **PARTITION INTO PATHS OF LENGTH 2 belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partitionIntoP3s_mem_NP :
    partitionIntoP3sDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  constructor
  · intro h
    cases hx : bitDecode (α := PartitionIntoP3sInstance) x with
    | none => simp [partitionIntoP3sDec, hx] at h
    | some i =>
      obtain ⟨n, es⟩ := i
      simp only [partitionIntoP3sDec, hx, decide_eq_true_eq] at h
      obtain ⟨c, hc, hl⟩ := complete hx h.1 h.2
      exact ⟨bitEncode c, by simpa using hl, (verify_iff _ _).mpr
        ⟨_, c, hx, bitDecode_bitEncode _, hc⟩⟩
  · rintro ⟨w, -, hw⟩
    obtain ⟨⟨n, es⟩, c, hx, -, hc⟩ := (verify_iff x w).mp hw
    simp only [partitionIntoP3sDec, hx, decide_eq_true_eq]
    exact sound hc

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoP3s
