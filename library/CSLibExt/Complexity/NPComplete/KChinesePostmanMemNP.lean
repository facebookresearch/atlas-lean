/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KChinesePostmanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# k-CHINESE POSTMAN belongs to NP

A certificate is a list of closed walks from the depot `s`. `check` asks that the instance is well
formed, that there are at most `k` walks, that each walk is a closed walk from `s` of length at
most the bound `K`, and that every edge is traversed by a step of some walk.

* `isCycleFrom_iff`: a list of undirected steps along edges is a closed walk from `s` exactly when
  `s` followed by the ends of the steps is the list of their starts followed by `s`. `check` tests
  this equation.
* `check_sound`: a passing certificate gives `k` closed walks from `s` within the bound that
  traverse every edge: its walks, and empty ones.
* `exists_certificate`: a yes-instance passes a certificate that keeps, for each edge, a walk that
  traverses it, drops repeated choices, and makes each walk short. Removing the steps between two
  occurrences of the same step that traverse no new edge leaves a closed walk from `s` with the
  same edges and no greater length (`isCycleFrom_remove`), and by the pigeonhole principle, on the
  step and the number of edges traversed before it, a closed walk with more than `2 m (m + 1)` steps
  has two such occurrences, `m` the number of edges (`exists_short`). The certificate has at most
  `16 (|x| + 1)⁴` bits, `x` the encoding of the instance.
* `polyRaw_check`: the check is a raw polynomial-time map, as
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` asks.
* `kChinesePostman_mem_NP`: k-CHINESE POSTMAN belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KChinesePostman

open MetaMathlibExt BitstringEncoding
open ChinesePostmanMixedGraphs (Step stepEnds stepLength)
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (PolyDecodable polyDecodable_bool polyDecodable_list polyDecodable_nat
  polyDecodable_prod)

/-! ### Short closed walks -/

-- A list of steps is a closed walk from `s` exactly when its steps are undirected and along edges
-- of the multigraph, and `s` followed by their ends is the list of their starts followed by `s`.
private theorem isCycleFrom_iff {i : KChinesePostmanInstance} {w : List Step} :
    IsCycleFrom i w ↔ (∀ st ∈ w, st.1 = false ∧ st.2.1 < i.2.1.length) ∧
      i.2.2.1 :: w.map (fun st => (stepEnds (mixed i) st).2) =
        w.map (fun st => (stepEnds (mixed i) st).1) ++ [i.2.2.1] := by
  have key : ∀ (w : List Step) (u : ℕ), u :: w.map (fun st => (stepEnds (mixed i) st).2) =
      w.map (fun st => (stepEnds (mixed i) st).1) ++ [i.2.2.1] ↔
        w.IsChain (fun a b => (stepEnds (mixed i) a).2 = (stepEnds (mixed i) b).1) ∧
          (∀ st ∈ w.head?, (stepEnds (mixed i) st).1 = u) ∧
          (∀ st ∈ w.getLast?, (stepEnds (mixed i) st).2 = i.2.2.1) ∧ (w = [] → u = i.2.2.1) := by
    intro w
    induction w with
    | nil => simp
    | cons a w ih =>
      intro u
      rw [List.map_cons, List.map_cons, List.cons_append, List.cons.injEq, ih]
      cases w with
      | nil => simp [eq_comm]
      | cons b w => simp [List.isChain_cons_cons, eq_comm]; tauto
  rw [IsCycleFrom, key]
  simp

-- If the steps at the positions `a` and `b` of a closed walk from `s` are the same, then the first
-- `a` steps followed by the steps from position `b` on form a closed walk from `s`.
private theorem isCycleFrom_remove {i : KChinesePostmanInstance} {w : List Step}
    (hw : IsCycleFrom i w) {a b : ℕ} (ha : a < w.length) (hb : b < w.length) (h : w[a] = w[b]) :
    IsCycleFrom i (w.take a ++ w.drop b) := by
  obtain ⟨hf, hc⟩ := isCycleFrom_iff.mp hw
  refine isCycleFrom_iff.mpr ⟨fun st hst => hf st ((List.mem_append.mp hst).elim
    List.mem_of_mem_take List.mem_of_mem_drop), ?_⟩
  have h₁ := congrArg (List.take (a + 1)) hc
  have h₂ := congrArg (List.drop (b + 1)) hc
  rw [List.take_append_of_le_length (by simpa using ha), ← List.map_take,
    List.take_succ_eq_append_getElem ha, List.take_succ_cons, ← List.map_take] at h₁
  rw [List.drop_append_of_le_length (by simpa using hb), ← List.map_drop, List.drop_succ_cons,
    ← List.map_drop] at h₂
  rw [List.map_append, ← List.cons_append, h₁, h₂, List.drop_eq_getElem_cons hb, h]
  simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
    List.nil_append]

-- Every closed walk from `s` has a sublist that is a closed walk from `s` with at most
-- `2 m (m + 1)` steps traversing the same edges, `m` the number of edges.
private theorem exists_short {i : KChinesePostmanInstance} (w : List Step)
    (hw : IsCycleFrom i w) : ∃ w', IsCycleFrom i w' ∧ w'.Sublist w ∧
      (∀ st ∈ w, ∃ st' ∈ w', st'.2.1 = st.2.1) ∧
      w'.length ≤ i.2.1.length * 2 * (i.2.1.length + 1) := by
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst h
    by_cases hlen : w.length ≤ i.2.1.length * 2 * (i.2.1.length + 1)
    · exact ⟨w, hw, List.Sublist.refl w, fun st hst => ⟨st, hst, rfl⟩, hlen⟩
    -- The edges that the first `t` steps traverse.
    let seen (t : ℕ) : Finset ℕ := ((w.take t).map fun st => st.2.1).toFinset
    have hseen (t : ℕ) : (seen t).card < i.2.1.length + 1 := by
      refine Nat.lt_succ_of_le ((Finset.card_le_card fun j hj => ?_).trans_eq
        (Finset.card_range i.2.1.length))
      obtain ⟨st, hst, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
      exact Finset.mem_range.mpr (hw.1 st (List.mem_of_mem_take hst)).2
    obtain ⟨a, b, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun t : Fin w.length => (((⟨w[t].2.1, (hw.1 _ (List.getElem_mem _)).2⟩, w[t].2.2),
        ⟨(seen t).card, hseen t⟩) : (Fin i.2.1.length × Bool) × Fin (i.2.1.length + 1)))
      (by simpa using hlen)
    wlog hab : a < b generalizing a b
    · exact this b a hne.symm he.symm (by omega)
    simp only [Prod.mk.injEq, Fin.mk.injEq] at he
    have hst : w[a] = w[b] := Prod.ext ((hw.1 _ (List.getElem_mem _)).1.trans
      (hw.1 _ (List.getElem_mem _)).1.symm) (Prod.ext he.1.1 he.1.2)
    have hs : seen a = seen b := Finset.eq_of_subset_of_card_le (fun j hj => by
      simp only [seen, List.mem_toFinset, List.mem_map] at hj ⊢
      exact hj.imp fun _ h => ⟨List.take_subset_take_left w hab.le h.1, h.2⟩) he.2.symm.le
    obtain ⟨w', hw', hsub, hcov, hshort⟩ := ih (w.take a ++ w.drop b).length
      (by simp only [List.length_append, List.length_take, List.length_drop]; omega) _
      (isCycleFrom_remove hw a.2 b.2 hst) rfl
    refine ⟨w', hw', hsub.trans ?_, fun st hst => ?_, hshort⟩
    · conv_rhs => rw [← List.take_append_drop a w]
      exact (List.drop_sublist_drop_left w hab.le).append_left _
    · rw [← List.take_append_drop b w] at hst
      rcases List.mem_append.mp hst with h | h
      · have hj : st.2.1 ∈ seen a := hs ▸ List.mem_toFinset.mpr (List.mem_map_of_mem h)
        obtain ⟨st₁, hst₁, he₁⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
        obtain ⟨st₂, hst₂, he₂⟩ := hcov st₁ (List.mem_append_left _ hst₁)
        exact ⟨st₂, hst₂, he₂.trans he₁⟩
      · exact hcov st (List.mem_append_right _ h)

/-! ### The check -/

-- A certificate: a list of walks, each the list of its steps.
private abbrev Certificate := List (List Step)

-- The check of a walk of a certificate: it is a closed walk from `s` of length at most `K`.
private def walkOk (i : KChinesePostmanInstance) (w : List Step) : Bool :=
  w.all (fun st => !st.1 && decide (st.2.1 < i.2.1.length)) &&
    decide (i.2.2.1 :: w.map (fun st => (stepEnds (mixed i) st).2) =
      w.map (fun st => (stepEnds (mixed i) st).1) ++ [i.2.2.1]) &&
    !decide (i.2.2.2.2 < (w.map fun st => stepLength (mixed i) st).sum)

-- The check of a certificate against an instance.
private def check (i : KChinesePostmanInstance) (W : Certificate) : Bool :=
  i.2.1.all (fun e => decide (e.1 < i.1) && decide (e.2.1 < i.1)) &&
    decide (i.2.2.1 < i.1) && decide (0 < i.2.2.2.1) && decide (0 < i.2.2.2.2) &&
    !decide (i.2.2.2.1 < W.length) && (W.all fun w => walkOk i w) &&
    (List.range i.2.1.length).all fun j => W.any fun w => w.any fun st => decide (st.2.1 = j)

-- A certificate passes exactly when the instance is well formed and the certificate consists of at
-- most `k` closed walks from `s` within the bound that cover every edge.
private theorem check_iff {i : KChinesePostmanInstance} {W : Certificate} :
    check i W = true ↔ WellFormed i ∧ W.length ≤ i.2.2.2.1 ∧
      (∀ w ∈ W, IsCycleFrom i w ∧ (w.map (stepLength (mixed i))).sum ≤ i.2.2.2.2) ∧
      ∀ j < i.2.1.length, ∃ w ∈ W, ∃ st ∈ w, st.2.1 = j := by
  simp only [check, walkOk, WellFormed, isCycleFrom_iff, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.mem_range, and_assoc]

attribute [local fun_prop] PolyRaw.listSum in
-- The check is a raw polynomial-time map of the instance and the certificate.
private theorem polyRaw_check :
    PolyRaw fun z : KChinesePostmanInstance × Certificate => check z.1 z.2 := by
  simp only [check, walkOk, stepEnds, stepLength, mixed]
  fun_prop

-- A passing certificate gives a well-formed instance with `k` closed walks from `s`, the
-- certificate's walks and empty ones, that cover every edge within the bound.
private theorem check_sound {i : KChinesePostmanInstance} {W : Certificate}
    (h : check i W = true) : WellFormed i ∧ KChinesePostmanFeasible i := by
  obtain ⟨hwf, hlen, hW, hcov⟩ := check_iff.mp h
  refine ⟨hwf, W ++ List.replicate (i.2.2.2.1 - W.length) [], by simp [hlen], fun w hw => ?_,
    fun j hj => ?_⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact hW w hw
    · obtain rfl := List.eq_of_mem_replicate hw
      simp [isCycleFrom_iff]
  · obtain ⟨w, hw, h⟩ := hcov j hj
    exact ⟨w, List.mem_append_left _ hw, h⟩

-- A well-formed instance with `k` closed walks from `s` that cover every edge within the bound
-- passes a certificate of at most `16 (|x| + 1)⁴` bits, `x` the encoding of the instance: for each
-- edge one of these walks that traverses it, repeated choices dropped, and each walk made short.
private theorem exists_certificate {i : KChinesePostmanInstance} (hwf : WellFormed i)
    (hfeas : KChinesePostmanFeasible i) : ∃ W : Certificate, check i W = true ∧
      (bitEncode W).length ≤ 16 * ((bitEncode i).length + 1) ^ 4 := by
  obtain ⟨cycles, hlen, hcyc, hcov⟩ := hfeas
  choose! f hf st hst he using hcov
  choose! g hg hsub hgc hgl using exists_short (i := i)
  have hA : ((List.range i.2.1.length).map f).dedup ⊆ cycles := fun w hw => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hw)
    exact hf j (List.mem_range.mp hj)
  have hAk := ((List.nodup_dedup _).subperm hA).length_le
  have hAm := (List.dedup_sublist ((List.range i.2.1.length).map f)).length_le
  rw [List.length_map, List.length_range] at hAm
  refine ⟨((List.range i.2.1.length).map f).dedup.map g, check_iff.mpr ⟨hwf, ?_, ?_,
    fun j hj => ?_⟩, ?_⟩
  · rwa [List.length_map, ← hlen]
  · refine List.forall_mem_map.mpr fun w hw => ?_
    obtain ⟨hc, hK⟩ := hcyc w (hA hw)
    exact ⟨hg w hc, (((hsub w hc).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans hK⟩
  · obtain ⟨st', hst', he'⟩ := hgc _ (hcyc _ (hf j hj)).1 _ (hst j hj)
    exact ⟨_, List.mem_map_of_mem (List.mem_dedup.mpr (List.mem_map_of_mem
      (List.mem_range.mpr hj))), st', hst', he'.trans (he j hj)⟩
  · have hm : i.2.1.length ≤ (bitEncode i).length := (PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    generalize (bitEncode i).length = N at hm ⊢
    refine (PolyRaw.length_encode_list_le _ (N * 2 * (N + 1) * (2 * (2 * N + 5) + 1))
      (List.forall_mem_map.mpr fun w hw => ?_)).trans ?_
    · have hc := (hcyc w (hA hw)).1
      refine (PolyRaw.length_encode_list_le _ (2 * N + 5) fun s hs => ?_).trans
        (Nat.mul_le_mul_right _ ((hgl w hc).trans (by gcongr)))
      have h₁ := ((hg w hc).1 s hs).2
      have h₂ : s.2.1.size ≤ s.2.1 := Nat.size_le.mpr Nat.lt_two_pow_self
      simp only [PolyRaw.length_encode_prod, PolyRaw.encode_bool, List.length_singleton,
        BinaryNatEncoding.length_bitEncode]
      omega
    · rw [List.length_map]
      refine (Nat.mul_le_mul_right _ (hAm.trans hm)).trans ?_
      ring_nf
      omega

/-- **k-CHINESE POSTMAN belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kChinesePostman_mem_NP :
    kChinesePostmanDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hb := polyCanonical_bool
  have db := polyDecodable_bool
  have hi : PolyCanonical KChinesePostmanInstance :=
    polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn
      (polyCanonical_prod hn hn))) (polyCanonical_prod hn (polyCanonical_prod hn hn)))
  have di : PolyDecodable KChinesePostmanInstance :=
    polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn
      (polyDecodable_prod dn dn))) (polyDecodable_prod dn (polyDecodable_prod dn dn)))
  have hc : PolyCanonical Certificate :=
    polyCanonical_list (polyCanonical_list (polyCanonical_prod hb (polyCanonical_prod hn hb)))
  have dc : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_list (polyDecodable_prod db (polyDecodable_prod dn db)))
  refine mem_NP_of_polyRaw hi di hc dc (P := fun i => WellFormed i ∧ KChinesePostmanFeasible i)
    (fun x => ?_) polyRaw_check (fun _ _ => check_sound) (16 * (Polynomial.X + 1) ^ 4)
    fun i h => ?_
  · cases h : bitDecode (α := KChinesePostmanInstance) x <;> simp [kChinesePostmanDec, h]
  · simpa using exists_certificate h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.KChinesePostman
