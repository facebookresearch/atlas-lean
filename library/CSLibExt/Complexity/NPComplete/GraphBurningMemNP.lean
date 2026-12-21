/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphBurningDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin

/-!
# GRAPH BURNING belongs to NP

Both the vertex count `n` and the number of rounds `k` are binary. Listing all vertices or
all rounds could therefore cost exponentially many bits. Instead the certificate gives a sorted
list `R` of vertices with their burn times, and a list `I` of explicit ignitions. Each recorded
vertex either has an ignition at its time or has a neighbour recorded at a strictly earlier time.
The verifier checks that a time never ignites two different vertices. Three binary counts certify
that `r = |R|`, `m + r = n`, `m + b = k` and `|I| ≤ b`: there are enough unused rounds to light
each of the `m` unrecorded vertices individually.

For completeness it suffices to record the edge endpoints and vertex zero. Use the earliest
arrival from any ignition for each time. Every omitted vertex is isolated, so it has its own
ignition, distinct from those recorded. The edge list is checked with the GRAPH COLORING
verifier for `n` colors. All checks on the decoded data are implemented by polynomial-time
operations on frames, without expanding a binary count into a list.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GraphBurning

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MaximumLeafSpanningTree (ascending ascending_iff gcInst gcCheck_eq decode_shift)
open MaximumWeightConnectedSubgraph (polyNatAdd size_decodeNat_le)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Rows := List (ℕ × ℕ)
private abbrev Certificate := Rows × Rows × Rows × ℕ × ℕ × ℕ

private def spreads (E : Rows) (p q : ℕ × ℕ) : Bool :=
  decide (q.2 < p.2) && E.any fun e =>
    decide (e = (p.1, q.1)) || decide (e = (q.1, p.1))

private def justified (E R I : Rows) (k : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.2 < k) && ((I.any fun q => decide (p = q)) || R.any (spreads E p))

private def consistent (p q : ℕ × ℕ) : Bool :=
  !decide (p.2 = q.2) || decide (p.1 = q.1)

private def check (n : ℕ) (E : Rows) (k : ℕ) (C R I : Rows) (r m b : ℕ) : Bool :=
  GraphColoring.Verification.ok n n E C && decide (1 < k) &&
    ascending Prod.fst R (n, 0) && decide (R.length = r) && decide (m + r = n) &&
    decide (m + b = k) && !decide (b < I.length) &&
    (I.all fun p => I.all (consistent p)) && R.all (justified E R I k)

/-! ### Soundness -/

/-- Reserve one unused round per unlisted vertex, then honour the explicit ignitions. -/
private theorem schedule {n k : ℕ} {R I : Rows} (hn : 0 < n)
    (hR : (R.map Prod.fst).Nodup) (hb : ∀ p ∈ R, p.1 < n)
    (hcount : n - R.length + I.length ≤ k) (hi : ∀ p ∈ I, ∀ q ∈ I, consistent p q = true) :
    ∃ x : Fin k → Fin n, (∀ v j, (v.val, j.val) ∈ I → x j = v) ∧
      ∀ v, v.val ∉ R.map Prod.fst → ∃ j, x j = v := by
  classical
  let U := Finset.range n \ (R.map Prod.fst).toFinset
  let T := Finset.range k \ (I.map Prod.snd).toFinset
  have hu : (R.map Prod.fst).toFinset ⊆ Finset.range n := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact Finset.mem_range.mpr (hb p hp)
  have hcard : Fintype.card U ≤ Fintype.card T := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_sdiff_of_subset hu,
      List.toFinset_card_of_nodup hR, List.length_map, Finset.card_range]
    have h₁ := Finset.le_card_sdiff (I.map Prod.snd).toFinset (Finset.range k)
    have h₂ := (I.map Prod.snd).toFinset_card_le
    simp only [Finset.card_range, List.length_map] at h₁ h₂
    unfold T
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let slot (a : U) : Fin k := ⟨(f a).val, Finset.mem_range.mp (Finset.mem_sdiff.mp (f a).2).1⟩
  let vertex (a : U) : Fin n := ⟨a.val, Finset.mem_range.mp (Finset.mem_sdiff.mp a.2).1⟩
  have hs : Function.Injective slot := fun _ _ h =>
    f.injective (Subtype.ext (congrArg Fin.val h))
  let y := Function.extend slot vertex (fun _ => (⟨0, hn⟩ : Fin n))
  let x (j : Fin k) := if h : ∃ v : Fin n, (v.val, j.val) ∈ I then h.choose else y j
  refine ⟨x, ?_, ?_⟩
  · intro v j hv
    have h : ∃ u : Fin n, (u.val, j.val) ∈ I := ⟨v, hv⟩
    rw [show x j = h.choose by simp [x, h]]
    exact Fin.ext (by simpa [consistent] using hi _ h.choose_spec _ hv)
  · intro v hv
    let a : U := ⟨v.val, Finset.mem_sdiff.mpr
      ⟨Finset.mem_range.mpr v.isLt, fun ha => hv (List.mem_toFinset.mp ha)⟩⟩
    have h : ¬∃ u : Fin n, (u.val, (slot a).val) ∈ I := by
      rintro ⟨u, hu'⟩
      exact (Finset.mem_sdiff.mp (f a).2).2
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hu', rfl⟩))
    refine ⟨slot a, ?_⟩
    simp only [x, h, ↓reduceDIte, y, hs.extend_apply]
    rfl

private theorem check_sound {n k r m b : ℕ} {E C R I : Rows}
    (h : check n E k C R I r m b = true) :
    WellFormed (n, E, k) ∧ GraphBurningFeasible (n, E, k) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, hk⟩, ha⟩, hr⟩, hm⟩, hmb⟩, hI⟩, hi⟩, hj⟩ := h
  obtain ⟨hne, hp, hb⟩ := ascending_iff.mp ha
  have hn : 0 < n := by
    obtain ⟨p, h⟩ := List.exists_mem_of_ne_nil R hne
    exact Nat.zero_lt_of_lt (hb p h)
  have hw := (GraphColoring.Verification.sound hc).1
  obtain ⟨x, hx, hu⟩ := schedule (k := k) hn (hp.imp ne_of_lt) hb (by omega) hi
  refine ⟨⟨hw, hn, hk⟩, x, ?_⟩
  let G := Graph (n, E, k)
  have reaches : ∀ p ∈ R, ∀ v : Fin n, v.val = p.1 →
      ∃ j : Fin k, ∃ w : G.Walk v (x j), j.val + w.length ≤ p.2 := by
    intro p hpr
    induction hd : p.2 using Nat.strong_induction_on generalizing p with
    | _ d ih =>
      intro v hv
      have ht := hj p hpr
      simp only [justified, spreads, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
        decide_eq_true_eq] at ht
      rcases ht with ⟨ht, (⟨q, hq, he⟩ | ⟨q, hq, hlt, e, he, heq⟩)⟩
      · let j : Fin k := ⟨p.2, ht⟩
        have hvj : x j = v := hx v j (by simpa [j, hv, ← he] using hq)
        refine ⟨j, ?_⟩
        rw [hvj]
        exact ⟨.nil, by simp [j, hd]⟩
      · let u : Fin n := ⟨q.1, hb q hq⟩
        obtain ⟨j, w, hw'⟩ := ih q.2 (hlt.trans_eq hd) q hq rfl u rfl
        have hne' : e.1 ≠ e.2 := (hw.2 e he).2.2.1
        have hadj : G.Adj v u := by
          change v ≠ u ∧ ((v.val, u.val) ∈ E ∨ (u.val, v.val) ∈ E)
          rw [hv]
          rcases heq with rfl | rfl
          · exact ⟨fun h => hne' (hv.symm.trans (congrArg Fin.val h)), Or.inl he⟩
          · exact ⟨fun h => hne' ((congrArg Fin.val h).symm.trans hv), Or.inr he⟩
        exact ⟨j, .cons hadj w, by rw [SimpleGraph.Walk.length_cons]; omega⟩
  intro v
  change ∃ j : Fin k, G.edist (x j) v ≤ ((k - 1 - j.val : ℕ) : ℕ∞)
  by_cases hv : v.val ∈ R.map Prod.fst
  · obtain ⟨p, hp', hval⟩ := List.mem_map.mp hv
    obtain ⟨j, w, hw'⟩ := reaches p hp' v hval.symm
    have ht := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (hj p hp')).1
    refine ⟨j, ?_⟩
    rw [SimpleGraph.edist_comm]
    exact (SimpleGraph.edist_le w).trans (ENat.natCast_le_natCast.mpr (by omega))
  · obtain ⟨j, hj'⟩ := hu v hv
    exact ⟨j, by simp [hj']⟩

/-! ### Completeness -/

/-- At the first arrival time, the vertex is lit directly or has an earlier neighbour. -/
private theorem arrival {n k : ℕ} (G : SimpleGraph (Fin n)) (x : Fin k → Fin n)
    (hx : ∀ v, ∃ j : Fin k, G.edist (x j) v ≤ ((k - 1 - j.val : ℕ) : ℕ∞)) :
    ∃ t : Fin n → Fin k, ∀ v, x (t v) = v ∨ ∃ u, G.Adj v u ∧ t u < t v := by
  classical
  let P (v : Fin n) (d : ℕ) := ∃ j : Fin k, ∃ w : G.Walk v (x j), j.val + w.length = d
  have h : ∀ v, ∃ d, P v d ∧ d < k := by
    intro v
    obtain ⟨j, hj⟩ := hx v
    rw [SimpleGraph.edist_comm] at hj
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (ne_of_lt (lt_of_le_of_lt hj (ENat.natCast_lt_top _)))
    rw [← hw, ENat.natCast_le_natCast] at hj
    exact ⟨_, ⟨j, w, rfl⟩, by omega⟩
  let t (v : Fin n) : Fin k := ⟨Nat.find (h v), (Nat.find_spec (h v)).2⟩
  refine ⟨t, fun v => ?_⟩
  have hmin : P v (t v).val := (Nat.find_spec (h v)).1
  obtain ⟨j, w, hw⟩ := hmin
  have hstep : ∀ {a b} (p : G.Walk a b), a = b ∧ p.length = 0 ∨
      ∃ u, G.Adj a u ∧ ∃ q : G.Walk u b, q.length < p.length := by
    intro a b p
    cases p with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons he q => exact Or.inr ⟨_, he, q, by simp⟩
  rcases hstep w with ⟨he, hz⟩ | ⟨u, hu, q, hq⟩
  · have hj : j = t v := Fin.ext (by omega)
    exact Or.inl (hj ▸ he.symm)
  · have hle : (t u).val ≤ j.val + q.length :=
      Nat.find_min' (h u) ⟨⟨j, q, rfl⟩, by omega⟩
    exact Or.inr ⟨u, hu, show (t u).val < (t v).val by omega⟩

/-- On a nonempty feasible graph there are at most `2 * |E| + 1` records with consistent
ignitions and enough remaining rounds for the omitted vertices. -/
private theorem sparse_rows {n k : ℕ} {E : Rows} (hn : 0 < n)
    (hf : GraphBurningFeasible (n, E, k)) :
    ∃ R I : Rows, ascending Prod.fst R (n, 0) = true ∧
      (I.all fun p => I.all (consistent p)) = true ∧ R.all (justified E R I k) = true ∧
      R.length ≤ 2 * E.length + 1 ∧ I.length ≤ R.length ∧ n - R.length + I.length ≤ k ∧
      (∀ p ∈ R, p.1 < n ∧ p.2 < k) ∧ (∀ p ∈ I, p.1 < n ∧ p.2 < k) := by
  classical
  let G := Graph (n, E, k)
  obtain ⟨x, hx⟩ := hf
  obtain ⟨t, ht⟩ := arrival (n := n) (k := k) G x hx
  let S : Finset (Fin n) := Finset.univ.filter fun v => v.val = 0 ∨ ∃ u, G.Adj v u
  have memS {v : Fin n} : v ∈ S ↔ v.val = 0 ∨ ∃ u, G.Adj v u := by simp [S]
  have hS : S.Nonempty := ⟨⟨0, hn⟩, memS.mpr (Or.inl rfl)⟩
  have hs : S.card ≤ 2 * E.length + 1 := by
    let L := 0 :: (E.map Prod.fst ++ E.map Prod.snd)
    have hsub : S.image Fin.val ⊆ L.toFinset := by
      intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      apply List.mem_toFinset.mpr
      rcases memS.mp hv with h | ⟨u, hu⟩
      · exact List.mem_cons.mpr (Or.inl h)
      · change v ≠ u ∧ ((v.val, u.val) ∈ E ∨ (u.val, v.val) ∈ E) at hu
        apply List.mem_cons_of_mem
        apply List.mem_append.mpr
        rcases hu.2 with he | he
        · exact Or.inl (List.mem_map.mpr ⟨_, he, rfl⟩)
        · exact Or.inr (List.mem_map.mpr ⟨_, he, rfl⟩)
    have hh := (Finset.card_le_card hsub).trans L.toFinset_card_le
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hh
    simpa [L, two_mul] using hh
  let A := S.filter fun v => x (t v) = v
  have hA {v} : v ∈ A ↔ v ∈ S ∧ x (t v) = v := Finset.mem_filter
  have budget : n - S.card + A.card ≤ k := by
    have hem : ∀ v ∈ Sᶜ ∪ A, x (t v) = v := by
      intro v hv
      rcases Finset.mem_union.mp hv with h | h
      · exact (ht v).resolve_right fun ⟨u, hu, _⟩ =>
          Finset.mem_compl.mp h (memS.mpr (Or.inr ⟨u, hu⟩))
      · exact (hA.mp h).2
    have hd : Disjoint Sᶜ A := Finset.disjoint_left.mpr fun _ hv ha =>
      Finset.mem_compl.mp hv (hA.mp ha).1
    have hi : Set.InjOn t ↑(Sᶜ ∪ A) := fun v hv u hu h =>
      (hem v hv).symm.trans ((congrArg x h).trans (hem u hu))
    have hcard := ((Sᶜ ∪ A).image t).card_le_univ
    rwa [Finset.card_image_iff.mpr hi, Finset.card_union_of_disjoint hd, Finset.card_compl,
      Fintype.card_fin, Fintype.card_fin] at hcard
  let row (v : Fin n) := (v.val, (t v).val)
  let R := S.sort.map row
  let I := A.toList.map row
  have hr : R.length = S.card := by simp [R]
  have hi : I.length = A.card := by simp [I]
  have hbound (v : Fin n) : (row v).1 < n ∧ (row v).2 < k := ⟨v.isLt, (t v).isLt⟩
  refine ⟨R, I, ascending_iff.mpr ⟨?_, ?_, ?_⟩, ?_, ?_, by omega, ?_, by omega, ?_, ?_⟩
  · exact List.ne_nil_of_length_pos (hr.symm ▸ Finset.card_pos.mpr hS)
  · rw [List.pairwise_map, List.pairwise_map]
    exact S.sortedLT_sort.pairwise
  · exact fun p hp => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp; exact v.isLt
  · simp only [I, List.all_eq_true, List.forall_mem_map, Finset.mem_toList]
    intro v hv u hu
    simp only [consistent, row, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    by_cases he : (t v).val = (t u).val
    · exact Or.inr (congrArg Fin.val ((hA.mp hv).2.symm.trans
        ((congrArg x (Fin.ext he)).trans (hA.mp hu).2)))
    · exact Or.inl he
  · refine List.all_eq_true.mpr fun p hp => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    simp only [justified, spreads, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      List.any_eq_true]
    refine ⟨(t v).isLt, ?_⟩
    rcases ht v with he | ⟨u, hu, he⟩
    · have ha := hA.mpr ⟨by simpa using hv, he⟩
      exact Or.inl ⟨row v, List.mem_map.mpr ⟨v, Finset.mem_toList.mpr ha, rfl⟩, rfl⟩
    · have hus := memS.mpr (Or.inr ⟨v, hu.symm⟩)
      refine Or.inr ⟨row u, List.mem_map.mpr ⟨u, by simpa using hus, rfl⟩, he, ?_⟩
      change v ≠ u ∧ ((v.val, u.val) ∈ E ∨ (u.val, v.val) ∈ E) at hu
      exact hu.2.elim (fun h => ⟨_, h, Or.inl rfl⟩) (fun h => ⟨_, h, Or.inr rfl⟩)
  · rw [hr, hi]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  · intro p hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    exact hbound v
  · intro p hp
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
    exact hbound v

/-- Binary fields keep both sorts of records short, even when the vertex count and the
round bound are much larger than the number of edges. -/
private theorem check_complete {x : List Bool} {n k : ℕ} {E : Rows}
    (hx : bitDecode x = some (n, E, k)) (hw : WellFormed (n, E, k))
    (hf : GraphBurningFeasible (n, E, k)) :
    ∃ C R I r m b, check n E k C R I r m b = true ∧
      (bitEncode (C, R, I, r, m, b)).length ≤ 150 * (x.length + 1) ^ 2 := by
  obtain ⟨hwf, hn, hk⟩ := hw
  have hcol : GraphColoring.GraphColoringFeasible (n, E, n) := by
    simpa [GraphColoring.GraphColoringFeasible, GraphColoring.Graph] using
      (Cslib.Complexity.Karp.edgeGraph n E).colorable_of_fintype
  obtain ⟨C, hc, hl, hc'⟩ := GraphColoring.Verification.complete (K := n) hwf hcol
  obtain ⟨R, I, ha, hi, hj, hrl, hil, hb, hr', hi'⟩ := sparse_rows hn hf
  have hr : R.length ≤ n := by
    have hp := (ascending_iff.mp ha).2.1
    have hs : R.map Prod.fst ⊆ List.range n := by
      intro v hv
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hv
      exact List.mem_range.mpr (hr' p hp').1
    simpa using (List.subperm_of_subset (hp.imp ne_of_lt) hs).length_le
  let m := n - R.length
  let b := k - m
  refine ⟨C, R, I, R.length, m, b, ?_, ?_⟩
  · have h₁ : m + R.length = n := Nat.sub_add_cancel hr
    have h₂ : m + b = k := by unfold b m; omega
    have h₃ : ¬b < I.length := by unfold b m; omega
    have h₄ : 1 < k := hk
    simp [check, hc, h₄, ha, h₁, h₂, h₃, hi, hj]
  have hE := Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hsize : n.size ≤ x.length + 1 ∧ k.size ≤ x.length + 1 := by
    obtain ⟨p, y, rfl, hp, hy⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
    obtain ⟨q, z, rfl, _, hz⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hy
    have h₁ := size_decodeNat_le p
    have h₂ := size_decodeNat_le z
    rw [show decodeNat p = n from Option.some.inj hp] at h₁
    rw [show decodeNat z = k from Option.some.inj hz] at h₂
    simp only [List.length_append, length_delimit]
    omega
  have hrows (L : Rows) (hlen : L.length ≤ 2 * E.length + 1)
      (h : ∀ p ∈ L, p.1 < n ∧ p.2 < k) : (bitEncode L).length ≤ 18 * (x.length + 1) ^ 2 := by
    rw [GraphColoring.Verification.encoded_pairs_length]
    refine le_trans (List.sum_le_length_nsmul _ (6 * (x.length + 1) + 3) ?_) ?_
    · intro a ha'
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha'
      have h₁ := (Nat.size_le_size (h p hp).1.le).trans hsize.1
      have h₂ := (Nat.size_le_size (h p hp).2.le).trans hsize.2
      omega
    · rw [List.length_map, smul_eq_mul]
      nlinarith
  have hR := hrows R hrl hr'
  have hI := hrows I (hil.trans hrl) hi'
  have hC := GraphColoring.Verification.witness_length_le C _ hc'
  rw [hl] at hC
  have hcsize : (bitEncode C).length ≤ 15 * (x.length + 1) ^ 2 := by nlinarith
  have h₁ := (Nat.size_le_size hr).trans hsize.1
  have h₂ := (Nat.size_le_size (show m ≤ n from Nat.sub_le _ _)).trans hsize.1
  have h₃ := (Nat.size_le_size (show b ≤ k from Nat.sub_le _ _)).trans hsize.2
  change (delimit (bitEncode C) ++ (delimit (bitEncode R) ++ (delimit (bitEncode I) ++
    (delimit (bitEncode R.length) ++ (delimit (bitEncode m) ++ bitEncode b))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-! ### Reading the raw fields -/

private abbrev Bits := List Bool

private def row (p : Bits) := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def onEdge (c e : Bits) : Bool :=
  decide (row e = row c) || decide (row e = (row c).swap)

-- The context contains the edge list and the later record.
private def earlier (c q : Bits) : Bool :=
  decide ((row q).2 < (row (afterFrame c)).2) &&
    anyF onEdge (delimit (firstFrame (afterFrame c)) ++ firstFrame q) (firstFrame c)

-- The context contains the round bound, ignition list, edge list and records.
private def rowCheck (c p : Bits) : Bool :=
  decide ((row p).2 < decodeNat (firstFrame c)) &&
    (anyF (fun a z => decide (row a = row z)) p (firstFrame (afterFrame c)) ||
      anyF earlier (delimit (firstFrame (afterFrame (afterFrame c))) ++ p)
        (afterFrame (afterFrame (afterFrame c))))

private def fields (N E K C R I r m b : Bits) : Bool :=
  GraphColoring.Verification.gcCheck (gcInst N E) C && decide (1 < decodeNat K) &&
    all2 (fun _ p q => decide ((row p).1 < (row q).1)) [] R
      (afterFrame R ++ delimit (delimit N ++ [])) && frameCountEq r R &&
    decide (decodeNat m + decodeNat r = decodeNat N) &&
    decide (decodeNat m + decodeNat b = decodeNat K) && !frameLt b I &&
    (allF (fun l p => allF (fun a z => consistent (row a) (row z)) p l) I I) &&
    allF rowCheck (delimit K ++ (delimit I ++ (delimit E ++ R))) R

private def raw (x w : Bits) : Bool :=
  fields (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
    (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
    (firstFrame (afterFrame (afterFrame (afterFrame w))))
    (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))
    (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := GraphBurningInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && raw q.1 q.2

private theorem row_eq {p : Bits} {a : ℕ × ℕ} (hp : bitDecode p = some a) : row p = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hp
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem rowCheck_eq {E R I K p : Bits} {es rs is' : Rows} {k : ℕ} {a : ℕ × ℕ}
    (he : bitDecode E = some es) (hr : bitDecode R = some rs) (hi : bitDecode I = some is')
    (hk : bitDecode K = some k) (hp : bitDecode p = some a) :
    rowCheck (delimit K ++ (delimit I ++ (delimit E ++ R))) p = justified es rs is' k a := by
  simp only [rowCheck, firstFrame_delimit, afterFrame_delimit, row_eq hp, Option.some.inj hk,
    justified]
  congr 1
  congr 1
  · refine anyF_decode hi fun q d hq => ?_
    rw [row_eq hp, row_eq hq]
  · refine anyF_decode hr fun q d hq => ?_
    simp only [earlier, firstFrame_delimit, afterFrame_delimit, row_eq hp, row_eq hq, spreads]
    congr 1
    refine anyF_decode he fun e g hg => ?_
    have hpair : row (delimit (firstFrame p) ++ firstFrame q) = (a.1, d.1) := by
      simp only [row, firstFrame_delimit, afterFrame_delimit]
      change ((row p).1, (row q).1) = _
      rw [row_eq hp, row_eq hq]
    rw [onEdge, row_eq hg, hpair]
    rfl

private theorem fields_eq {N E K C R I r m b : Bits} {n k u v w : ℕ} {es cs rs is' : Rows}
    (hn : bitDecode N = some n) (he : bitDecode E = some es) (hk : bitDecode K = some k)
    (hc : bitDecode C = some cs) (hr : bitDecode R = some rs) (hi : bitDecode I = some is')
    (hu : bitDecode r = some u) (hv : bitDecode m = some v) (hw : bitDecode b = some w) :
    fields N E K C R I r m b = check n es k cs rs is' u v w := by
  have hs : bitDecode (α := ℕ × ℕ) (delimit N ++ []) = some (n, 0) := by
    simp only [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
      undelimit_delimit, Option.bind_some, hn]
    rfl
  have ha := all2_decode (P := fun _ p q => decide ((row p).1 < (row q).1)) (c := [])
    (Q := fun a d => decide (a.1 < d.1)) hr (decode_shift hr hs) (by
      intro p q a d hp hq
      rw [row_eq hp, row_eq hq])
  have hcon : allF (fun l p => allF (fun a z => consistent (row a) (row z)) p l) I I =
      is'.all fun a => is'.all (consistent a) := by
    refine allF_decode hi fun p a hp => ?_
    refine allF_decode hi fun q d hq => ?_
    rw [row_eq hp, row_eq hq]
  have hrow := allF_decode (P := rowCheck) hr fun p a hp => rowCheck_eq he hr hi hk hp
  simp only [fields, check, ascending, gcCheck_eq hn he hc, ha, frameCountEq_decode hr,
    frameLt_decode hi, hcon, hrow, Option.some.inj hn, Option.some.inj hk, Option.some.inj hu,
    Option.some.inj hv, Option.some.inj hw]

private theorem verify_eq {x w : Bits} {n k r m b : ℕ} {E C R I : Rows}
    (hx : bitDecode x = some (n, E, k)) (hw : bitDecode w = some (C, R, I, r, m, b)) :
    verify (x, w) = check n E k C R I r m b := by
  obtain ⟨hn, h₁⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields h₁
  obtain ⟨hc, h₂⟩ := decode_pair_fields hw
  obtain ⟨hr, h₃⟩ := decode_pair_fields h₂
  obtain ⟨hi, h₄⟩ := decode_pair_fields h₃
  obtain ⟨hu, h₅⟩ := decode_pair_fields h₄
  obtain ⟨hv, hb⟩ := decode_pair_fields h₅
  simp [verify, hx, hw, raw, fields_eq hn he hk hc hr hi hu hv hb]

/-! ### Polynomial time -/

private theorem polyRow : IsPolyTime fun s => rowCheck (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have edge : IsPolyTime fun s => onEdge (firstFrame s) (afterFrame s) := by
    simp only [onEdge, row, Prod.ext_iff, Prod.swap_prod_mk, Bool.decide_and]
    exact combine Bool.or
      (combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp A) (F.comp A)))
      (combine Bool.and (polyNatEq (A.comp F) (F.comp A)) (polyNatEq (A.comp A) (F.comp F)))
  have prev : IsPolyTime fun s => earlier (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (A.comp A) ((F.comp A).comp A))
      (polyAnyF edge (polyPack ((F.comp A).comp F) (A.comp F)) (F.comp F))
  have eq : IsPolyTime fun s => decide (row (firstFrame s) = row (afterFrame s)) := by
    simp only [row, Prod.ext_iff, Bool.decide_and]
    exact combine Bool.and (polyNatEq (F.comp F) (A.comp F)) (polyNatEq (F.comp A) (A.comp A))
  exact combine Bool.and (polyNatLt (A.comp A) (F.comp F)) (combine Bool.or
    (polyAnyF (P := fun a z => decide (row a = row z)) eq A ((F.comp A).comp F))
    (polyAnyF prev (polyPack (((F.comp A).comp A).comp F) A) (((F.comp A).comp A).comp A)))

private theorem polyFields {N E K C R I r m b : Bits → Bits} (hn : IsPolyTime N)
    (he : IsPolyTime E) (hk : IsPolyTime K) (hc : IsPolyTime C) (hr : IsPolyTime R)
    (hi : IsPolyTime I) (hu : IsPolyTime r) (hv : IsPolyTime m) (hw : IsPolyTime b) :
    IsPolyTime fun s => fields (N s) (E s) (K s) (C s) (R s) (I s) (r s) (m s) (b s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have const := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have gcInstPoly : IsPolyTime fun s => gcInst (N s) (E s) := by
    simp only [gcInst, List.append_assoc]
    exact polyPack hn (polyPack he hn)
  have gc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair gcInstPoly hc).comp
    GraphColoring.Verification.isPolyTime_gcCheck
  have asc := polyAll2 (P := fun _ p q => decide ((row p).1 < (row q).1))
    (polyNatLt ((A.comp F).comp F) ((A.comp A).comp F)) (const []) hr
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (hr.comp A)
      ((polyPack hn (const [])).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  have src : IsPolyTime fun s => consistent (row (firstFrame s)) (row (afterFrame s)) :=
    combine Bool.or (polyNotB (polyNatEq (F.comp A) (A.comp A))) (polyNatEq (F.comp F) (A.comp F))
  have unique := polyAllF (P := fun l p => allF (fun a z => consistent (row a) (row z)) p l)
    (polyAllF (P := fun a z => consistent (row a) (row z)) src A F) hi hi
  have rows := polyAllF polyRow (polyPack hk (polyPack hi (polyPack he hr))) hr
  have hk' : IsPolyTime fun s => decide (1 < decodeNat (K s)) := polyNatLt (const [true]) hk
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and gc hk') asc)
      (polyFrameCountEq hu hr)) (polyNatAdd hv hu hn)) (polyNatAdd hv hw hk))
        (polyNotB (polyFrameLt hw hi))) unique) rows

private theorem polyVerify : IsPolyTime verify := by
  have unframe : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have X := polyFirstFrame.comp unframe
  have W := polyAfterFrame.comp unframe
  have F := polyFirstFrame
  have A := polyAfterFrame
  have h := polyFields (X.comp F) ((X.comp A).comp F) ((X.comp A).comp A)
    (W.comp F) ((W.comp A).comp F) (((W.comp A).comp A).comp F)
    ((((W.comp A).comp A).comp A).comp F) (((((W.comp A).comp A).comp A).comp A).comp F)
    (((((W.comp A).comp A).comp A).comp A).comp A)
  have nat := polyDecodable_nat
  have pair := polyDecodable_prod nat nat
  have rows := polyDecodable_list pair
  have inst : PolyDecodable GraphBurningInstance :=
    polyDecodable_prod nat (polyDecodable_prod rows nat)
  have cert : PolyDecodable Certificate := polyDecodable_prod rows (polyDecodable_prod rows
    (polyDecodable_prod rows (polyDecodable_prod nat pair)))
  have hp := combine Bool.and (combine Bool.and (inst _ X) (cert _ W)) h
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hp fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [Function.comp_apply, he, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify, raw]

/-- **GRAPH BURNING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphBurning_mem_NP : graphBurningDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 150 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GraphBurningInstance) x with
  | none => simp [graphBurningDec, hx, verify]
  | some i =>
    obtain ⟨n, E, k⟩ := i
    simp only [graphBurningDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, R, I, r, m, b, hc, hl⟩ := check_complete hx hw hf
      refine ⟨bitEncode (C, R, I, r, m, b), by simpa using hl, ?_⟩
      exact (verify_eq hx (bitDecode_bitEncode _)).trans hc
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        obtain ⟨C, R, I, r, m, b⟩ := c
        rw [verify_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.GraphBurning
