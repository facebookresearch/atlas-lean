/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedKDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MaximumFixedLengthDisjointPathsFixedKMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameRows
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MAXIMUM LENGTH-BOUNDED DISJOINT PATHS with fixed `K ≥ 5` belongs to NP

A certificate lists the internal vertices of each path in order. An empty list represents the
single-edge path from `s` to `t`. The verifier uses the original binary vertex count and explicit
undirected edge list, and checks the bound on the number of edges in each path.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedK

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MaximumLengthBoundedDisjointPaths
open MaximumFixedLengthDisjointPathsFixedK (flatten_decode)
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameCount StreamScan
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open DecodedInputTests
open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)
private abbrev Rows := List (List ℕ)

private def adjacent (E : Edges) (a b : ℕ) : Prop := (a, b) ∈ E ∨ (b, a) ∈ E

private def rowOk (K : ℕ) (E : Edges) (s t : ℕ) (r : List ℕ) : Prop :=
  r.length < K ∧ (s :: (r ++ [t])).IsChain (adjacent E)

private def rowsOk (K : ℕ) (E : Edges) (s t : ℕ) (C : Rows) : Prop :=
  C.Nodup ∧ C.flatten.Nodup ∧ s ∉ C.flatten ∧ t ∉ C.flatten ∧ ∀ r ∈ C, rowOk K E s t r

/-! ### Verification on decoded lists -/

private def check (K : ℕ) (i : FixedBoundInstance) (C : Rows) : Prop :=
  WellFormed (withBound i K) ∧ C.length = i.2.2.2.2 ∧ rowsOk K i.2.1 i.2.2.1 i.2.2.2.1 C

-- Executable form of the same predicate for the verifier tests.
private def verify (K : ℕ) (q : Bits × Bits) : Bool :=
  (bitDecode (α := FixedBoundInstance) q.1).any fun i =>
    (bitDecode (α := Rows) q.2).any fun C =>
      @decide (check K i C) (by
        letI decAdj : DecidableRel (adjacent i.2.1) := fun _ _ => by
          unfold adjacent
          infer_instance
        unfold check WellFormed rowsOk rowOk
        infer_instance)

-- Count canonical frames, so different encodings of the same entry are counted together.
private theorem checksNodup {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} (hb : PolyCanonical β) (hl : Reads l) :
    Checks (fun x => (l x).Nodup) := by
  classical
  obtain ⟨C, hc, ec⟩ := polyCanonical_list hb
  obtain ⟨L, hL, eL⟩ := hl
  refine ⟨_, (polyPair (hL.comp hc) (polyConst [true, true])).comp
    (isPolyTime_countCheck false), fun h => ?_⟩
  simp only [Function.comp_apply, ec _ _ (eL h), FrameRows.countCheck_bitEncode,
    decide_eq_true_eq]

private theorem checkPoly {K : ℕ} (hK : 0 < K) :
    Checks (fun z : FixedBoundInstance × Rows => check K z.1 z.2) := by
  have z := Reads.self (α := FixedBoundInstance × Rows)
  have n := z.fst.fst
  have E := z.fst.snd.fst
  have s := z.fst.snd.snd.fst
  have t := z.fst.snd.snd.snd.fst
  have J := z.fst.snd.snd.snd.snd
  have C := z.snd
  have flat : Reads (fun z : FixedBoundInstance × Rows => z.2.flatten) :=
    ⟨_, polyAfterFrame.comp (show IsPolyTime unframeBits from polyBlocks _ _ _),
      fun h => flatten_decode (decode_pair_fields h).2⟩
  simp only [check, WellFormed, hK, true_and, rowsOk]
  apply Checks.and
  · refine Checks.and (Checks.and (checksNodup (polyCanonical_prod polyCanonical_nat
      polyCanonical_nat) E) (Checks.all E ?_)) ?_
    · have e := (Reads.self (α := (FixedBoundInstance × Rows) × ℕ × ℕ)).snd
      exact (Checks.lt e.fst n.lift).and ((Checks.lt e.snd n.lift).and
        ((Checks.eq e.fst e.snd).not.and (Checks.edge E.lift e.snd e.fst).not))
    · exact (Checks.lt s n).and ((Checks.lt t n).and ((Checks.eq s t).not.and
        ((Checks.lt (Reads.const 0) J).and ((Decoded.Test.le J n).and
          (Decoded.Test.le (Reads.const K) n)))))
  apply Checks.and (Checks.lengthEq C J)
  -- The row test also excludes repeated empty rows, which flattening alone cannot see.
  apply Checks.and (checksNodup (polyCanonical_list polyCanonical_nat) C)
  apply Checks.and (checksNodup polyCanonical_nat flat)
  apply Checks.and (Checks.mem s flat).not
  apply Checks.and (Checks.mem t flat).not
  apply Checks.all C
  have r := (Reads.self (α := (FixedBoundInstance × Rows) × List ℕ)).snd
  simp only [rowOk, ← List.cons_append, List.isChain_cons_append_singleton_iff_forall₂]
  apply Checks.and (Checks.lt (Decoded.Readable.len r) (Reads.const K))
  exact BusRouting.Reads.zip (BusRouting.Reads.cons s.lift r) (BusRouting.Reads.snoc r t.lift)
    (p := fun x => adjacent x.1.1.2.1)
    ((Checks.edge E.lift.lift Reads.self.snd.fst Reads.self.snd.snd).or
      (Checks.edge E.lift.lift Reads.self.snd.snd Reads.self.snd.fst))

private theorem rows_pairwise {C : Rows} (hC : C.flatten.Nodup) {i j : Fin C.length}
    (hij : i ≠ j) : (C.get i).Disjoint (C.get j) := by
  have h := (List.nodup_flatten.mp hC).2
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact h.rel_get_of_lt hlt
  · exact (h.rel_get_of_lt hlt).symm

/-! ### From certificates to paths and back -/

open SimpleGraph in
private theorem walk_interior {n : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (w : G.Walk u v) (hne : u ≠ v) :
    w.support.map Fin.val = u.val :: (w.support.tail.dropLast.map Fin.val ++ [v.val]) := by
  have ht : w.support.tail ≠ [] := by
    have hlen := w.length_support
    have hp := w.not_nil_of_ne hne
    have hpos : 0 < w.length := Nat.pos_of_ne_zero (fun h => hp (Walk.length_eq_zero_iff.mp h))
    rw [← List.length_pos_iff, List.length_tail, hlen]
    omega
  have h := List.dropLast_append_getLast ht
  rw [List.getLast_tail, Walk.getLast_support] at h
  simpa only [List.map_cons, List.map_append, List.map_nil, Walk.cons_tail_support] using
    (congrArg (fun l => (u :: l).map Fin.val) h).symm

private theorem covered {E : Edges} {s t : ℕ} {r : List ℕ}
    (h : (s :: (r ++ [t])).IsChain (adjacent E)) : r ++ [t] ⊆ E.map Prod.fst ++ E.map Prod.snd := by
  rw [← List.cons_append, List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip] at h
  rw [← List.map_snd_zip (l₁ := s :: r) (l₂ := r ++ [t]) (by simp)]
  intro a ha
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp ha
  rcases h.2 huv with he | he
  · exact List.mem_append_right _ (List.mem_map_of_mem (f := Prod.snd) he)
  · exact List.mem_append_left _ (List.mem_map_of_mem (f := Prod.fst) he)

private theorem row_vertex_lt {n s t J K a : ℕ} {E : Edges} {r : List ℕ}
    (hw : WellFormed (n, E, s, t, J, K)) (hr : (s :: (r ++ [t])).IsChain (adjacent E))
    (ha : a ∈ r) : a < n := by
  rcases List.mem_append.mp (covered hr (List.mem_append_left _ ha)) with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact (hw.1.2 e he).1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact (hw.1.2 e he).2.1

private theorem path_of_row {n s t J K : ℕ} {E : Edges} {r : List ℕ}
    (hw : WellFormed (n, E, s, t, J, K)) (hr : rowOk K E s t r)
    (hd : (s :: (r ++ [t])).Nodup) :
    ∃ p : (Graph (n, E, s, t, J, K)).Path ⟨s, hw.2.1⟩ ⟨t, hw.2.2.1⟩,
      p.val.support.map Fin.val = s :: (r ++ [t]) ∧ p.val.length ≤ K := by
  let u : Fin n := ⟨s, hw.2.1⟩
  let v : Fin n := ⟨t, hw.2.2.1⟩
  have hb (a : ℕ) (ha : a ∈ r) : a < n := row_vertex_lt hw hr.2 ha
  let l := u :: (r.attach.map (fun a => (⟨a.val, hb a.val a.property⟩ : Fin n)) ++ [v])
  have hm : l.map Fin.val = s :: (r ++ [t]) := by simp [l, u, v, Function.comp_def]
  have hc : l.IsChain (Graph (n, E, s, t, J, K)).Adj := by
    have h := hr.2
    rw [← hm, List.isChain_map] at h
    refine h.imp fun a b hab => ⟨?_, hab⟩
    rcases hab with he | he
    · exact fun e => (hw.1.2 _ he).2.2.1 (congrArg Fin.val e)
    · exact fun e => (hw.1.2 _ he).2.2.1 (congrArg Fin.val e.symm)
  let p := SimpleGraph.Walk.ofSupport l (by simp [l]) hc
  let w := p.copy (show l.head _ = u by simp [l]) (show l.getLast _ = v by simp [l])
  have hs : w.support.map Fin.val = s :: (r ++ [t]) := by
    simp only [w, SimpleGraph.Walk.support_copy, p, SimpleGraph.Walk.support_ofSupport, hm]
  have hpath := SimpleGraph.Walk.IsPath.mk' (List.Nodup.of_map Fin.val (hs.symm ▸ hd))
  refine ⟨⟨w, hpath⟩, hs, ?_⟩
  change w.length ≤ K
  have hlen := congrArg List.length hs
  simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_cons,
    List.length_append, List.length_nil] at hlen
  have := hr.1
  omega

private theorem feasible_of_rows {n s t J K : ℕ} {E : Edges} {C : Rows}
    (hw : WellFormed (n, E, s, t, J, K)) (hl : C.length = J) (hc : rowsOk K E s t C) :
    MaximumLengthBoundedDisjointPathsFeasible (n, E, s, t, J, K) := by
  subst J
  obtain ⟨hC, hflat, hs, ht, hr⟩ := hc
  have hnd (r : List ℕ) (hm : r ∈ C) : (s :: (r ++ [t])).Nodup := by
    have h := (List.nodup_flatten.mp hflat).1 _ hm
    rw [List.nodup_cons, List.nodup_append']
    refine ⟨?_, h, by simp, List.disjoint_left.mpr ?_⟩
    · exact fun ha => (List.mem_append.mp ha).elim
        (fun hb => hs (List.mem_flatten.mpr ⟨r, hm, hb⟩))
        (fun hb => hw.2.2.2.1 (List.mem_singleton.mp hb))
    · intro a ha hm'
      exact ht (List.mem_flatten.mpr ⟨r, hm, List.mem_singleton.mp hm' ▸ ha⟩)
  choose paths hsupport hlength using fun j : Fin C.length =>
    path_of_row hw (hr _ (C.get_mem j)) (hnd _ (C.get_mem j))
  refine ⟨hw.2.1, hw.2.2.1, paths, ?_, ?_, hlength⟩
  · intro i j h
    apply hC.get_inj_iff.mp
    have he := congrArg (fun p : (Graph (n, E, s, t, C.length, K)).Path
      ⟨s, hw.2.1⟩ ⟨t, hw.2.2.1⟩ => p.val.support.map Fin.val) h
    rw [hsupport, hsupport] at he
    exact List.append_cancel_right (List.cons.inj he).2
  · intro i j hij a ha hb
    have hi := List.mem_map_of_mem (f := Fin.val) ha
    have hj := List.mem_map_of_mem (f := Fin.val) hb
    rw [hsupport] at hi hj
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hi hj
    by_cases h : a.val = s ∨ a.val = t
    · exact h.imp Fin.ext Fin.ext
    · obtain ⟨hsa, hta⟩ := not_or.mp h
      exact False.elim (List.disjoint_left.mp (rows_pairwise hflat hij)
        ((hi.resolve_left hsa).resolve_right hta) ((hj.resolve_left hsa).resolve_right hta))

private theorem rows_of_feasible {n s t J K : ℕ} {E : Edges}
    (hst : s ≠ t) (hf : MaximumLengthBoundedDisjointPathsFeasible (n, E, s, t, J, K)) :
    ∃ C : Rows, C.length = J ∧ rowsOk K E s t C := by
  obtain ⟨hs, ht, paths, hinj, hd, hl⟩ := hf
  let row (j : Fin J) := (paths j).val.support.tail.dropLast.map Fin.val
  have hm (j) : (paths j).val.support.map Fin.val = s :: (row j ++ [t]) :=
    walk_interior _ (fun e => hst (congrArg Fin.val e))
  have hn (j) : (s :: (row j ++ [t])).Nodup :=
    hm j ▸ (paths j).property.support_nodup.map Fin.val_injective
  have hi (j) : (row j).Nodup ∧ s ∉ row j ∧ t ∉ row j := by
    have h := hn j
    rw [List.nodup_cons, List.nodup_append'] at h
    exact ⟨h.2.1, fun h' => h.1 (List.mem_append_left _ h'),
      fun h' => List.disjoint_left.mp h.2.2.2 h' (by simp)⟩
  refine ⟨List.ofFn row, List.length_ofFn, List.nodup_ofFn.mpr ?_,
    List.nodup_flatten.mpr ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j hij
    apply hinj
    apply Subtype.ext
    apply SimpleGraph.Walk.support_injective
    apply (List.map_injective_iff.mpr Fin.val_injective)
    rw [hm, hm, hij]
  · exact List.forall_mem_ofFn_iff.mpr fun j => (hi j).1
  · refine List.pairwise_ofFn.mpr fun i j hij => List.disjoint_left.mpr ?_
    intro a ha hb
    have hap : a ∈ (paths i).val.support.map Fin.val := by simp [hm, ha]
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hap
    have hvj : v ∈ (paths j).val.support := by
      rw [← List.mem_map_of_injective Fin.val_injective, hm]
      simp [hb]
    rcases hd i j hij.ne v hv hvj with h | h
    · exact (hi j).2.1 (by simpa [h] using hb)
    · exact (hi j).2.2 (by simpa [h] using hb)
  · intro h
    obtain ⟨r, hr, ha⟩ := List.mem_flatten.mp h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact (hi j).2.1 ha
  · intro h
    obtain ⟨r, hr, ha⟩ := List.mem_flatten.mp h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact (hi j).2.2 ha
  · refine List.forall_mem_ofFn_iff.mpr fun j => ⟨?_, ?_⟩
    · have he := congrArg List.length (hm j)
      simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_cons,
        List.length_append, List.length_nil] at he
      have hlj : (paths j).val.length ≤ K := hl j
      omega
    · rw [← hm]
      exact List.isChain_map_of_isChain Fin.val (fun _ _ h => h.2) (paths j).val.isChain_adj_support

/-! ### Bounding the certificate in bits -/

private theorem certificate_length {x : Bits} {n s t J K : ℕ} {E : Edges} {C : Rows}
    (hx : bitDecode x = some (n, E, s, t, J)) (hw : WellFormed (n, E, s, t, J, K))
    (hc : rowsOk K E s t C) :
    (bitEncode C).length ≤ (2 * x.length) * (2 * (K * (2 * x.length + 1)) + 1) := by
  let vertices := E.map Prod.fst ++ E.map Prod.snd
  have key_mem (r : List ℕ) : r.headD t ∈ r ++ [t] := by cases r <;> simp
  have hk (r) (hr : r ∈ C) : r.headD t ∈ vertices := covered (hc.2.2.2.2 r hr).2 (key_mem r)
  have hd : (C.map (·.headD t)).Nodup := by
    rw [List.Nodup, List.pairwise_map, List.pairwise_iff_get]
    intro i j hij
    have hneq : C.get i ≠ C.get j := fun h => hij.ne (hc.1.get_inj_iff.mp h)
    have hdis := rows_pairwise hc.2.1 hij.ne
    have hs (a : Fin C.length) : t ∉ C.get a := fun h =>
      hc.2.2.2.1 (List.mem_flatten.mpr ⟨_, C.get_mem a, h⟩)
    have hsi := hs i
    have hsj := hs j
    cases hi : C.get i <;> cases hj : C.get j <;> simp_all [List.disjoint_left]
    all_goals grind
  have hj := hd.length_le_of_subset (show C.map (·.headD t) ⊆ vertices from
    fun a ha => by obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha; exact hk r hr)
  have hC : C.length ≤ 2 * x.length := by
    simp only [List.length_map, vertices, List.length_append] at hj
    have he := decoded_middle_list_length_le hx
    omega
  obtain ⟨N, r, hx', hn, _⟩ := decoded_pair_parts hx
  have hn' : n.size ≤ x.length := by
    have h := MinimumEquivalentDigraph.size_decodeNat_le N
    rw [Option.some.inj hn] at h
    rw [hx', List.length_append, length_delimit]
    omega
  refine (length_bitEncode_list_le (l := C) (m := K * (2 * x.length + 1)) ?_).trans
    (Nat.mul_le_mul_right _ hC)
  intro l hl
  obtain ⟨hlen, hchain⟩ := hc.2.2.2.2 l hl
  exact (list_nat_encode_length_le l x.length fun a ha =>
    (Nat.size_le_size (row_vertex_lt hw hchain ha).le).trans hn').trans
      (Nat.mul_le_mul_right _ hlen.le)

/-- **MAXIMUM LENGTH-BOUNDED DISJOINT PATHS belongs to NP for every fixed `K ≥ 5`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumLengthBoundedDisjointPathsFixedK_mem_NP (K : ℕ) (hK : 5 ≤ K) :
    fixedBoundDec K ∈ Cslib.Complexity.NP := by
  classical
  have hp : 0 < K := by omega
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have inst : PolyDecodable FixedBoundInstance := polyDecodable_prod nat
    (polyDecodable_prod (polyDecodable_list pair) (polyDecodable_prod nat pair))
  have cert : PolyDecodable Rows := polyDecodable_list (polyDecodable_list nat)
  refine mem_NP_of_checks (check := check K) (good := fun i => WellFormed (withBound i K) ∧
    MaximumLengthBoundedDisjointPathsFeasible (withBound i K)) inst cert
    (2 * Polynomial.X * (2 * (Polynomial.C K * (2 * Polynomial.X + 1)) + 1))
    (fun x => ?_) (checkPoly hp) (fun i C h => ?_) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := FixedBoundInstance) x <;> simp [fixedBoundDec, hx]
  · exact ⟨h.1, feasible_of_rows h.1 h.2.1 h.2.2⟩
  · obtain ⟨C, hl, hc⟩ := rows_of_feasible h.1.2.2.2.1 h.2
    exact ⟨C, ⟨h.1, hl, hc⟩, by simpa using certificate_length hx h.1 hc⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsFixedK
