/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacityAssignmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# CAPACITY ASSIGNMENT belongs to NP

A certificate for an instance `(M, rows, K, J)` is a triple `(T, s₁, s₂)`: a list `T` of pairs
`(g, d)`, one per link, the cost and the delay penalty of the capacity chosen for that link, and
two numbers `s₁` and `s₂`, the unused parts of the two bounds. The check `check i (T, s₁, s₂)`
asks that the instance is well formed, that `T` has one pair per link and each pair occurs in the
row of its link, that the costs in `T` and `s₁` add up to `K`, and that the delay penalties in `T`
and `s₂` add up to `J`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed, feasible instance
  (each link takes the first position of its pair in its row), and a well-formed instance with an
  assignment `σ` whose total cost is at most `K` and whose total delay penalty is at most `J`
  passes the certificate of `σ`.
* `length_certificate_le`: the canonical encoding of a passing certificate is no longer than
  that of the instance. Each chosen pair comes from its row, and each slack is at most its bound.
* `capacityAssignment_mem_NP`: the polynomial-time check on decoded values gives membership in NP
  via `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CapacityAssignment

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- The certificate: a list of pairs `(g, d)`, one for each link, and two numbers `s₁` and `s₂`. -/
private abbrev Certificate := List (ℕ × ℕ) × ℕ × ℕ

/-- A row with one entry per capacity of `M`, each with positive cost and positive delay
penalty. -/
private def rowOk (M : List ℕ) (row : List (ℕ × ℕ)) : Bool :=
  decide (row.length = M.length) &&
    (row.zip M).all fun p => decide (0 < p.1.1) && decide (0 < p.1.2)

/-- Two entries `(g, d)` beside their capacities `x`, `a = ((g_a, d_a), x_a)` and
`b = ((g_b, d_b), x_b)`: if `x_a < x_b`, then `g_a ≤ g_b` and `d_b ≤ d_a`. -/
private def monoPair (a b : (ℕ × ℕ) × ℕ) : Bool :=
  !decide (a.2 < b.2) || (!decide (b.1.1 < a.1.1) && !decide (a.1.2 < b.1.2))

/-- A row with one entry per capacity of `M` whose every two entries, beside their capacities,
satisfy `monoPair`. -/
private def rowMono (M : List ℕ) (row : List (ℕ × ℕ)) : Bool :=
  decide (row.length = M.length) && (row.zip M).all fun a =>
    decide (row.length = M.length) && (row.zip M).all fun b => monoPair a b

/-- The check of a certificate `(T, s₁, s₂)` against a decoded instance `(M, rows, K, J)`. -/
private def check (i : CapacityAssignmentInstance) (T : Certificate) : Bool :=
  decide i.1.Nodup && i.1.all (fun x => decide (0 < x)) && i.2.1.all (rowOk i.1) &&
    i.2.1.all (rowMono i.1) && decide (0 < i.2.2.1) && decide (0 < i.2.2.2) &&
    (decide (i.2.1.length = T.1.length) && (i.2.1.zip T.1).all fun p => p.1.contains p.2) &&
    decide ((T.1.map Prod.fst).sum + T.2.1 = i.2.2.1) &&
    decide ((T.1.map Prod.snd).sum + T.2.2 = i.2.2.2)

-- Generic glue about zipped lists, private to this proof so that maintainers can fold it, with the
-- glue that sibling membership proofs carry, into shared lemmas later. The pair of entries at one
-- position of two lists is a pair of their zip.
private theorem getElem_mem_zip {α β : Type} {l₁ : List α} {l₂ : List β} {k : ℕ}
    (h₁ : k < l₁.length) (h₂ : k < l₂.length) : (l₁[k], l₂[k]) ∈ l₁.zip l₂ := by
  rw [List.mem_iff_getElem]
  exact ⟨k, by simp [List.length_zip, h₁, h₂], by simp [List.getElem_zip]⟩

-- Generic glue, as above: a pair of the zip of two lists is the pair of their entries at some
-- position.
private theorem exists_of_mem_zip {α β : Type} {l₁ : List α} {l₂ : List β} {p : α × β}
    (h : p ∈ l₁.zip l₂) : ∃ (k : ℕ) (h₁ : k < l₁.length) (h₂ : k < l₂.length),
      p = (l₁[k], l₂[k]) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  simp only [List.length_zip, Nat.lt_min] at hk
  exact ⟨k, hk.1, hk.2, by simp [List.getElem_zip]⟩

-- The entry of a link at a capacity position, inside the bounds of the instance.
private theorem entry_eq {i : CapacityAssignmentInstance} {c k : ℕ} (hc : c < i.2.1.length)
    (hk : k < i.2.1[c].length) : entry i c k = i.2.1[c][k] := by
  rw [entry, List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hk]

-- Follows the private `check_sound` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
/-- **Soundness.** A passing certificate gives a well-formed, feasible instance. -/
private theorem check_sound {i : CapacityAssignmentInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ CapacityAssignmentFeasible i := by
  obtain ⟨M, rows, K, J⟩ := i
  obtain ⟨ch, s₁, s₂⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hnd, hpos⟩, hrows⟩, hmono⟩, hK⟩, hJ⟩, hlen, hin⟩, hs₁⟩, hs₂⟩ := h
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrows
  simp only [rowMono, monoPair, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hmono
  -- Each link's pair is an entry of its row.
  have hmem : ∀ c : Fin rows.length, ch[c.1]'(hlen ▸ c.2) ∈ rows[c.1] := fun c =>
    List.contains_iff_mem.mp (hin _ (getElem_mem_zip c.2 (hlen ▸ c.2)))
  have hrl : ∀ c : Fin rows.length, rows[c.1].length = M.length := fun c =>
    (hrows _ (List.getElem_mem c.2)).1
  have hσ : ∀ c : Fin rows.length, rows[c.1].idxOf (ch[c.1]'(hlen ▸ c.2)) < M.length := fun c =>
    hrl c ▸ List.idxOf_lt_length_iff.mpr (hmem c)
  have hent : ∀ c : Fin rows.length,
      entry (M, rows, K, J) c (rows[c.1].idxOf (ch[c.1]'(hlen ▸ c.2))) = ch[c.1]'(hlen ▸ c.2) :=
    fun c => by
      rw [entry_eq c.2 (List.idxOf_lt_length_iff.mpr (hmem c))]
      exact List.getElem_idxOf _
  refine ⟨⟨hnd, hpos, fun row hr => ⟨(hrows row hr).1, fun e he => ?_⟩, ?_, hK, hJ⟩,
    fun c => ⟨_, hσ c⟩, ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    exact (hrows row hr).2 _ (getElem_mem_zip hk ((hrows row hr).1 ▸ hk))
  · intro c hc a ha b hb hab
    have hl : rows[c].length = M.length := (hrows _ (List.getElem_mem hc)).1
    rw [entry_eq hc (hl ▸ ha), entry_eq hc (hl ▸ hb)]
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hab
    have hm := (hmono _ (List.getElem_mem hc)).2 _ (getElem_mem_zip (hl ▸ ha) ha)
    rcases hm.2 _ (getElem_mem_zip (hl ▸ hb) hb) with h | h
    · exact absurd hab (not_lt.mpr h)
    · exact ⟨h.1, h.2⟩
  · simp only [hent]
    rw [Fintype.sum_equiv (finCongr hlen) (fun c => (ch[c.1]'(hlen ▸ c.2)).1)
      (fun c => (ch[c.1]).1) fun _ => rfl, Fin.sum_univ_fun_getElem ch Prod.fst]
    omega
  · simp only [hent]
    rw [Fintype.sum_equiv (finCongr hlen) (fun c => (ch[c.1]'(hlen ▸ c.2)).2)
      (fun c => (ch[c.1]).2) fun _ => rfl, Fin.sum_univ_fun_getElem ch Prod.snd]
    omega

/-- The pairs of an assignment `σ`: for each link `c`, the pair `entry i c (σ c)` at the position
that `σ` chooses. -/
private def chosenOf (i : CapacityAssignmentInstance) (σ : Fin i.2.1.length → Fin i.1.length) :
    List (ℕ × ℕ) :=
  List.ofFn fun c => entry i c (σ c)

/-- The certificate of an assignment `σ`: its pairs, then `K` minus the sum of their costs and `J`
minus the sum of their delay penalties, each truncated at `0`. -/
private def certificateOf (i : CapacityAssignmentInstance)
    (σ : Fin i.2.1.length → Fin i.1.length) : Certificate :=
  (chosenOf i σ, i.2.2.1 - ((chosenOf i σ).map Prod.fst).sum,
    i.2.2.2 - ((chosenOf i σ).map Prod.snd).sum)

-- The total cost and the total delay penalty of an assignment are the sums of its pairs.
private theorem sum_chosenOf (i : CapacityAssignmentInstance)
    (σ : Fin i.2.1.length → Fin i.1.length) (f : ℕ × ℕ → ℕ) :
    ((chosenOf i σ).map f).sum = ∑ c : Fin i.2.1.length, f (entry i c (σ c)) := by
  rw [chosenOf, List.map_ofFn, List.sum_ofFn]
  rfl

-- Follows the private `check_complete` of
-- `CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`.
/-- **Completeness.** A well-formed instance with an assignment `σ` whose total cost is at most
`K` and whose total delay penalty is at most `J` passes the certificate of `σ`. -/
private theorem check_complete {i : CapacityAssignmentInstance} (hw : WellFormed i)
    (σ : Fin i.2.1.length → Fin i.1.length)
    (h₁ : ∑ c : Fin i.2.1.length, (entry i c (σ c)).1 ≤ i.2.2.1)
    (h₂ : ∑ c : Fin i.2.1.length, (entry i c (σ c)).2 ≤ i.2.2.2) :
    check i (certificateOf i σ) = true := by
  obtain ⟨hnd, hpos, hrows, hmono, hK, hJ⟩ := hw
  have hs₁ := sum_chosenOf i σ Prod.fst
  have hs₂ := sum_chosenOf i σ Prod.snd
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hnd, hpos⟩, fun row hr => ?_⟩, fun row hr => ?_⟩, hK⟩, hJ⟩, ?_, fun p hp => ?_⟩,
    ?_⟩, ?_⟩
  · simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨(hrows row hr).1, fun p hp => ?_⟩
    exact (hrows row hr).2 _ (List.of_mem_zip hp).1
  · obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hr
    have hl := (hrows _ (List.getElem_mem hc)).1
    simp only [rowMono, monoPair, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    refine ⟨hl, fun a ha => ⟨hl, fun b hb => ?_⟩⟩
    obtain ⟨k, hk₁, hk₂, rfl⟩ := exists_of_mem_zip ha
    obtain ⟨l, hl₁, hl₂, rfl⟩ := exists_of_mem_zip hb
    by_cases hlt : i.1[k] < i.1[l]
    · have hm := hmono c hc k hk₂ l hl₂ (by
        rwa [List.getD_eq_getElem _ _ hk₂, List.getD_eq_getElem _ _ hl₂])
      rw [entry_eq hc hk₁, entry_eq hc hl₁] at hm
      exact Or.inr hm
    · exact Or.inl (not_lt.mp hlt)
  · simp [chosenOf]
  · obtain ⟨c, hc₁, hc₂, rfl⟩ := exists_of_mem_zip hp
    have hl := (hrows _ (List.getElem_mem hc₁)).1
    have hk : (σ ⟨c, hc₁⟩).1 < i.2.1[c].length := by
      rw [hl]
      exact (σ ⟨c, hc₁⟩).2
    refine List.contains_iff_mem.mpr ?_
    simp only [chosenOf, List.getElem_ofFn, entry_eq hc₁ hk]
    exact List.getElem_mem hk
  · exact decide_eq_true (by rw [hs₁]; exact Nat.add_sub_cancel' h₁)
  · exact decide_eq_true (by rw [hs₂]; exact Nat.add_sub_cancel' h₂)

/-! ### Polynomial time and certificate length -/

attribute [local fun_prop] PolyRaw.zip PolyRaw.listSum

private theorem polyCheck : PolyRaw (fun p : CapacityAssignmentInstance × Certificate =>
    check p.1 p.2) := by
  unfold check rowOk rowMono monoPair
  simp only [← List.dedup_eq_self, List.contains_eq_mem]
  fun_prop

/-- If a certificate passes the check, its canonical encoding is no longer than the canonical
encoding of the instance. -/
private theorem length_certificate_le {i : CapacityAssignmentInstance} {T : Certificate}
    (h : check i T = true) : (bitEncode T).length ≤ (bitEncode i).length := by
  obtain ⟨M, rows, K, J⟩ := i
  obtain ⟨ch, s₁, s₂⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨-, hlen, hin⟩, hK⟩, hJ⟩ := h
  have h₁ := PolyRaw.length_encode_nat_mono (show s₁ ≤ K by omega)
  have h₂ := PolyRaw.length_encode_nat_mono (show s₂ ≤ J by omega)
  have hch : (bitEncode ch).length ≤ (bitEncode rows).length := by
    have hm : List.Forall₂ (fun row e => e ∈ row) rows ch :=
      List.forall₂_iff_zip.mpr ⟨hlen, fun hp => hin _ hp⟩
    clear hlen hin hK hJ
    induction hm with
    | nil => exact le_rfl
    | cons he _ ih =>
      have := PolyRaw.length_encode_mem_le he
      simp only [PolyRaw.encode_cons, List.length_append, length_delimit]
      omega
  simp only [PolyRaw.length_encode_prod]
  omega

/-- **CAPACITY ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem capacityAssignment_mem_NP :
    capacityAssignmentDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CapacityAssignmentFeasible i)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_list hc)) hc))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hd)) hd))
    (polyCanonical_prod (polyCanonical_list hc) hc)
    (polyDecodable_prod (polyDecodable_list hd) hd)
    ?_ polyCheck (fun _ _ => check_sound) Polynomial.X ?_
  · intro x
    cases hx : bitDecode (α := CapacityAssignmentInstance) x <;> simp [capacityAssignmentDec, hx]
  · rintro i ⟨hw, σ, h₁, h₂⟩
    have h := check_complete hw σ h₁ h₂
    exact ⟨certificateOf i σ, h, by simpa using length_certificate_le h⟩

end MetaMathlibExt.Complexity.NPComplete.CapacityAssignment
