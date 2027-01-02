/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.List.Nodup

/-!
# NP membership for the unit-time multipurpose open shop with out-trees and release dates

The certificate supplies the job and stage index lists as well as matrices of start times and
machines. Checking the two index lists against the input lets us quantify over operations by
nested frame loops. No loop runs up to the binary machine count or makespan bound. For unit
operations disjointness is just inequality of starts, and completion bounds are pointwise.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespan

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed PrecedenceWellFormed Prec
  completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopPrecedenceSchedule IsMPMOpenShopSchedule)
open MultipurposeFlowShopInTreeReleaseMakespan
  (MultipurposeFlowShopInTreeReleaseMakespanInstance Job Stage releaseDate ImmediateSuccessor)
open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded

/-! ### Tests on decoded lists -/

private abbrev Bits := List Bool

section

variable {Γ α : Type} [BitstringEncoding Γ] [BitstringEncoding α] {a b : Γ → ℕ}

private theorem arcTest {l : Γ → List (ℕ × ℕ)} (hl : Readable l) (ha : Readable a)
    (hb : Readable b) : Test fun x => (a x, b x) ∈ l x := by
  simpa [← Prod.ext_iff] using Test.ex (R := fun x e => a x = e.1 ∧ b x = e.2) hl
    ((Test.eq ha.lift Readable.input.snd.fst).and (Test.eq hb.lift Readable.input.snd.snd))

private theorem nonemptyTest {l : Γ → List α} (hl : Readable l) : Test fun x => l x ≠ [] := by
  simpa only [List.length_pos_iff] using Test.lt (.const 0) hl.len

private theorem sameSetTest {l m : Γ → List ℕ} (hl : Readable l) (hm : Readable m) :
    Test fun x => (l x).toFinset = (m x).toFinset := by
  simpa only [Finset.Subset.antisymm_iff, Finset.subset_iff, List.mem_toFinset] using
    (Test.all hl (Test.mem (.snd .input) hm.lift)).and
      (Test.all hm (Test.mem (.snd .input) hl.lift))

/-! ### Validating the two index lists -/

private abbrev Indices := ℕ × List ℕ
private abbrev Matrix := List (List ℕ)
private abbrev Input := MultipurposeFlowShopInTreeReleaseMakespanInstance
private abbrev Cert := Indices × Indices × Matrix × Matrix

-- A list that contains 0 and the successor below `n` of each entry contains every index below `n`.
private theorem eq_range_iff (l : List ℕ) (n : ℕ) : l = List.range n ↔
    l.length = n ∧ (0 < n → 0 ∈ l) ∧ ∀ k ∈ l, l.getD k 0 = k ∧ (k + 1 < n → k + 1 ∈ l) := by
  constructor
  · rintro rfl
    simp +contextual
  · rintro ⟨rfl, hz, hs⟩
    have hm : ∀ k < l.length, k ∈ l := fun k hk => by
      induction k with
      | zero => exact hz hk
      | succ k ih => exact (hs k (ih (by omega))).2 hk
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    rw [← List.getD_eq_getElem l 0 hk, (hs k (hm k hk)).1, List.getElem_range]

private theorem indicesTest {z : Γ → Indices} {l : Γ → List α} (hz : Readable z)
    (hl : Readable l) :
    Test fun x => (l x).length = (z x).1 ∧ (z x).2 = List.range (z x).1 := by
  have k : Readable (Prod.snd : Γ × ℕ → ℕ) := .snd .input
  have hk := k.add (.const 1)
  simp only [eq_range_iff]
  exact (Test.eq hl.len hz.fst).and ((Test.eq hz.snd.len hz.fst).and
    (((Test.lt (.const 0) hz.fst).imp (Test.mem (.const 0) hz.snd)).and
      (Test.all hz.snd ((Test.eq (hz.snd.lift.get k 0) k).and
        ((Test.lt hk hz.fst.lift).imp (Test.mem hk hz.snd.lift))))))

end

/-! ### The decoded checker and its polynomial-time implementation -/

private def immediate (E : List (ℕ × ℕ)) (J : List ℕ) (j k : ℕ) : Prop :=
  (j, k) ∈ E ∧ ∀ c ∈ J, ¬ ((j, c) ∈ E ∧ (c, k) ∈ E)

private def environment (i : Input) (J S : List ℕ) : Prop :=
  let μ := i.2.1
  let r := i.2.2.1
  let E := i.2.2.2.1
  μ ≠ [] ∧ (∀ M ∈ μ, ∀ k ∈ M, k < i.1) ∧
    (∀ s ∈ S, ∀ t ∈ S, (μ.getD s []).toFinset = (μ.getD t []).toFinset → s = t) ∧
    (∀ M ∈ μ, M ≠ []) ∧ r ≠ [] ∧
    (∀ q ∈ E, q.1 < r.length ∧ q.2 < r.length) ∧
    (∀ j ∈ J, (j, j) ∉ E) ∧
    (∀ j ∈ J, ∀ k ∈ J, ∀ l ∈ J, (j, k) ∈ E → (k, l) ∈ E → (j, l) ∈ E) ∧
    ∀ k ∈ J, ∀ a ∈ J, ∀ b ∈ J, immediate E J a k → immediate E J b k → a = b

private def cell (M : Matrix) (j s : ℕ) := (M.getD j []).getD s 0

private def schedule (i : Input) (J S : List ℕ) (T A : Matrix) : Prop :=
  ∀ j ∈ J, ∀ s ∈ S,
    cell A j s < i.1 ∧ cell A j s ∈ i.2.1.getD s [] ∧
    ¬ cell T j s < i.2.2.1.getD j 0 ∧ cell T j s < i.2.2.2.2 ∧
    ∀ k ∈ J, ∀ t ∈ S,
      (j = k → s ≠ t → cell T j s ≠ cell T k t) ∧
      (¬ (j = k ∧ s = t) → cell A j s = cell A k t → cell T j s ≠ cell T k t) ∧
      ((j, k) ∈ i.2.2.2.1 → cell T j s < cell T k t)

private def accepts (i : Input) (w : Cert) : Prop :=
  (i.2.2.1.length = w.1.1 ∧ w.1.2 = List.range w.1.1) ∧
    (i.2.1.length = w.2.1.1 ∧ w.2.1.2 = List.range w.2.1.1) ∧
    environment i w.1.2 w.2.1.2 ∧ schedule i w.1.2 w.2.1.2 w.2.2.1 w.2.2.2

section

variable {Γ : Type} [BitstringEncoding Γ] {i : Γ → Input} {J S : Γ → List ℕ} {j k : Γ → ℕ}
  {T A : Γ → Matrix}

private theorem immediateTest {E : Γ → List (ℕ × ℕ)} (he : Readable E) (hJ : Readable J)
    (hj : Readable j) (hk : Readable k) :
    Test fun x => immediate (E x) (J x) (j x) (k x) :=
  (arcTest he hj hk).and (Test.all hJ
    ((arcTest he.lift hj.lift (.snd .input)).and (arcTest he.lift (.snd .input) hk.lift)).not)

private theorem environmentTest (hi : Readable i) (hJ : Readable J) (hS : Readable S) :
    Test fun x => environment (i x) (J x) (S x) := by
  have hμ := hi.snd.fst
  have hr := hi.snd.snd.fst
  have he := hi.snd.snd.snd.fst
  have u : Readable (Prod.snd : Γ × ℕ → ℕ) := .snd .input
  have v : Readable (Prod.snd : (Γ × ℕ) × ℕ → ℕ) := .snd .input
  have w : Readable (Prod.snd : ((Γ × ℕ) × ℕ) × ℕ → ℕ) := .snd .input
  have e : Readable fun x : ((Γ × ℕ) × ℕ) × ℕ => (i x.1.1.1).2.2.2.1 := he.lift.lift.lift
  have q : Readable (Prod.snd : Γ × (ℕ × ℕ) → ℕ × ℕ) := .snd .input
  unfold environment
  refine (nonemptyTest hμ).and (Test.and ?_ (Test.and ?_ ((Test.all hμ
    (nonemptyTest (.snd .input))).and ((nonemptyTest hr).and (Test.and ?_ (Test.and ?_
      (Test.and ?_ ?_)))))))
  · exact Test.all hμ (Test.all (.snd .input) (Test.lt (.snd .input) hi.fst.lift.lift))
  · exact Test.all hS (Test.all hS.lift ((sameSetTest (hμ.lift.lift.get u.lift [])
      (hμ.lift.lift.get v [])).imp (Test.eq u.lift v)))
  · exact Test.all he ((Test.lt q.fst hr.lift.len).and (Test.lt q.snd hr.lift.len))
  · exact Test.all hJ (arcTest he.lift u u).not
  · exact Test.all hJ (Test.all hJ.lift (Test.all hJ.lift.lift ((arcTest e u.lift.lift v.lift).imp
      ((arcTest e v.lift w).imp (arcTest e u.lift.lift w)))))
  · exact Test.all hJ (Test.all hJ.lift (Test.all hJ.lift.lift
      ((immediateTest e hJ.lift.lift.lift v.lift u.lift.lift).imp
        ((immediateTest e hJ.lift.lift.lift w u.lift.lift).imp (Test.eq v.lift w)))))

-- Missing matrix entries are read as 0: even a ragged witness specifies a total assignment.
private theorem cellRead (hT : Readable T) (hj : Readable j) (hk : Readable k) :
    Readable fun x => cell (T x) (j x) (k x) :=
  (hT.get hj []).get hk 0

private theorem scheduleTest (hi : Readable i) (hJ : Readable J) (hS : Readable S)
    (hT : Readable T) (hA : Readable A) :
    Test fun x => schedule (i x) (J x) (S x) (T x) (A x) := by
  have u : Readable (Prod.snd : Γ × ℕ → ℕ) := .snd .input
  have v : Readable (Prod.snd : (Γ × ℕ) × ℕ → ℕ) := .snd .input
  have w : Readable (Prod.snd : ((Γ × ℕ) × ℕ) × ℕ → ℕ) := .snd .input
  have z : Readable (Prod.snd : (((Γ × ℕ) × ℕ) × ℕ) × ℕ → ℕ) := .snd .input
  have a := cellRead hA.lift.lift u.lift v
  have t := cellRead hT.lift.lift u.lift v
  have a' := cellRead hA.lift.lift.lift.lift w.lift z
  have t' := cellRead hT.lift.lift.lift.lift w.lift z
  have dj : Test fun x : (((Γ × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2 = x.1.2 :=
    Test.eq u.lift.lift.lift w.lift
  have ds := Test.eq v.lift.lift z
  have dt := (Test.eq t.lift.lift t').not
  unfold schedule
  refine Test.all hJ (Test.all hS.lift ((Test.lt a hi.fst.lift.lift).and
    ((Test.mem a (hi.snd.fst.lift.lift.get v [])).and
      ((Test.lt t (hi.snd.snd.fst.lift.lift.get u.lift 0)).not.and
        ((Test.lt t hi.snd.snd.snd.snd.lift.lift).and
          (Test.all hJ.lift.lift (Test.all hS.lift.lift.lift ?_)))))))
  exact (dj.imp (ds.not.imp dt)).and (((dj.and ds).not.imp ((Test.eq a.lift.lift a').imp dt)).and
    ((arcTest hi.snd.snd.snd.fst.lift.lift.lift.lift u.lift.lift.lift w.lift).imp
      (Test.lt t.lift.lift t')))

private theorem acceptsTest : Test fun q : Input × Cert => accepts q.1 q.2 := by
  have hi : Readable (Prod.fst : Input × Cert → Input) := .fst .input
  have hw : Readable (Prod.snd : Input × Cert → Cert) := .snd .input
  exact (indicesTest hw.fst hi.snd.snd.fst).and ((indicesTest hw.snd.fst hi.snd.fst).and
    ((environmentTest hi hw.fst.snd hw.snd.fst.snd).and
      (scheduleTest hi hw.fst.snd hw.snd.fst.snd hw.snd.snd.fst hw.snd.snd.snd)))

end

private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ accepts i c := by
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hm := polyDecodable_list hl
  have hz := polyDecodable_prod hn hl
  exact acceptsTest.verifier
    (polyDecodable_prod hn (polyDecodable_prod hm (polyDecodable_prod hl
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn)) hn))))
    (polyDecodable_prod hz (polyDecodable_prod hz (polyDecodable_prod hm hm)))

/-! ### Agreement with the scheduling predicates -/

private theorem overRange {n : ℕ} {p : ℕ → Prop} :
    (∀ j ∈ List.range n, p j) ↔ ∀ j : Fin n, p j.val :=
  ⟨fun h j => h _ (List.mem_range.mpr j.isLt), fun h j e => h ⟨j, List.mem_range.mp e⟩⟩

private theorem getFin {α : Type} (l : List α) (d : α) (j : Fin l.length) :
    l.getD j.val d = l.get j := List.getD_eq_getElem l d j.isLt

private theorem distinctStages (μ : Matrix) :
    (∀ s t : Fin μ.length, (μ.get s).toFinset = (μ.get t).toFinset → s.val = t.val) ↔
      (μ.map List.toFinset).Nodup := by
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h s t he
    apply Fin.ext
    exact h ⟨s, by simpa using s.isLt⟩ ⟨t, by simpa using t.isLt⟩ (by
      simpa [List.get_eq_getElem] using he)
  · intro h s t he
    have e := @h ⟨s, by simp⟩ ⟨t, by simp⟩ (by simpa [List.get_eq_getElem] using he)
    simpa only [Fin.ext_iff] using e

private theorem environment_iff (i : Input) :
    environment i (List.range i.2.2.1.length) (List.range i.2.1.length) ↔ WellFormed i := by
  simp only [environment, immediate, overRange, getFin, distinctStages, WellFormed,
    StagesWellFormed, PrecedenceWellFormed, ImmediateSuccessor, Prec, Fin.ext_iff]
  constructor
  · rintro ⟨hμ, hb, hd, hm, hr, he, hirr, ht, ho⟩
    exact ⟨⟨hμ, hb, hd⟩, hm, hr, ⟨he, { irrefl := hirr, trans := ht }⟩, ho⟩
  · rintro ⟨⟨hμ, hb, hd⟩, hm, hr, ⟨he, horder⟩, ho⟩
    exact ⟨hμ, hb, hd, hm, hr, he, horder.toIrrefl.irrefl, horder.toIsTrans.trans, ho⟩

private def table (i : Input) (f : Job i → Stage i → ℕ) : Matrix :=
  List.ofFn fun j => List.ofFn (f j)

private theorem table_cell (i : Input) (f : Job i → Stage i → ℕ) (j : Job i) (s : Stage i) :
    cell (table i f) j s = f j s := by
  unfold cell table
  rw [List.getD_eq_getElem _ [] (by simp), List.getElem_ofFn,
    List.getD_eq_getElem _ 0 (by simp), List.getElem_ofFn]

private theorem schedule_sound {i : Input} {T A : Matrix}
    (h : schedule i (List.range i.2.2.1.length) (List.range i.2.1.length) T A) :
    MultipurposeOpenShopOutTreeReleaseMakespanFeasible i := by
  simp only [schedule, overRange, getFin] at h
  let σ := fun (j : Job i) (s : Stage i) => cell T j s
  let a := fun (j : Job i) (s : Stage i) => (⟨cell A j s, (h j s).1⟩ : Fin i.1)
  refine ⟨σ, a, ⟨⟨fun j s => (h j s).2.1, ?_, ?_⟩, ?_⟩,
    fun j s => le_of_not_gt (h j s).2.2.1, ?_⟩
  · intro j s t hst
    simpa [Nat.Ico_succ_singleton, σ] using
      ((h j s).2.2.2.2 j t).1 rfl (mt Fin.ext hst)
  · intro j s k t hne ha
    have hn : ¬ (j.val = k.val ∧ s.val = t.val) := fun e =>
      hne (Prod.ext (Fin.ext e.1) (Fin.ext e.2))
    simpa [Nat.Ico_succ_singleton, σ] using
      ((h j s).2.2.2.2 k t).2.1 hn (congrArg Fin.val ha)
  · intro j k hjk t
    exact Finset.sup_le fun s _ => ((h j s).2.2.2.2 k t).2.2 hjk
  · intro j
    exact Finset.sup_le fun s _ => (h j s).2.2.2.1

private theorem schedule_complete {i : Input} {σ : Job i → Stage i → ℕ}
    {a : Job i → Stage i → Fin i.1}
    (h : IsMPMOpenShopPrecedenceSchedule i.1 i.2.1 i.2.2.2.1 σ a)
    (hr : ∀ j s, releaseDate i j ≤ σ j s)
    (hb : ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2) :
    schedule i (List.range i.2.2.1.length) (List.range i.2.1.length)
      (table i σ) (table i fun j s => (a j s).val) := by
  simp only [schedule, overRange, getFin, table_cell]
  obtain ⟨⟨hm, hj, ha⟩, hp⟩ := h
  simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at hj ha
  refine fun j s => ⟨(a j s).isLt, hm j s, not_lt_of_ge (hr j s),
    Finset.sup_le_iff.mp (hb j) s (Finset.mem_univ _), fun k t => ⟨?_, ?_, ?_⟩⟩
  · intro e hst
    obtain rfl := Fin.ext e
    exact hj j s t (mt (congrArg Fin.val) hst)
  · intro hn he
    exact ha j s k t (by simpa [Prod.ext_iff, Fin.ext_iff] using hn) (Fin.ext he)
  · intro he
    exact Finset.sup_le_iff.mp (hp j k he t) s (Finset.mem_univ _)

/-! ### The canonical witness has cubic bit length -/

private def witness (i : Input) (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1) :
    Cert :=
  ((i.2.2.1.length, List.range i.2.2.1.length), (i.2.1.length, List.range i.2.1.length),
    table i σ, table i fun j s => (a j s).val)

-- These bound bit lengths at a natural number and are polynomials at `Polynomial.X`.
private def indexSize {R : Type} [Semiring R] (n : R) := pairSize n (listSize n n)
private def tableSize {R : Type} [Semiring R] (n : R) := listSize n (listSize n (n + 1))
private def certSize {R : Type} [Semiring R] (n : R) :=
  pairSize (indexSize n) (pairSize (indexSize n) (pairSize (tableSize n) (tableSize n)))

private theorem index_length {n N : ℕ} (hn : n ≤ N) :
    (bitEncode (n, List.range n)).length ≤ indexSize N :=
  pair_bound ((BinaryNatEncoding.length_bitEncode n).trans_le
    ((Nat.size_le.mpr Nat.lt_two_pow_self).trans hn))
    (bounded_nat_list_encode_length_le _ _ (by simpa using hn)
      fun _ h => (List.mem_range.mp h).trans_le hn)

private theorem table_length {i : Input} {N : ℕ} (hj : i.2.2.1.length ≤ N) (hs : i.2.1.length ≤ N)
    (f : Job i → Stage i → ℕ) (hf : ∀ j s, (f j s).size ≤ N + 1) :
    (bitEncode (table i f)).length ≤ tableSize N := by
  refine list_bound (by simpa [table] using hj) fun row hrow => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
  refine list_bound (by simpa using hs) fun x hx => ?_
  obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hx
  exact (BinaryNatEncoding.length_bitEncode _).trans_le (hf j s)

private theorem witness_length {x : Bits} {i : Input} (hx : bitDecode x = some i)
    (σ : Job i → Stage i → ℕ) (a : Job i → Stage i → Fin i.1)
    (hb : ∀ j, completionTime (fun _ _ => 1) σ j ≤ i.2.2.2.2) :
    (bitEncode (witness i σ a)).length ≤ certSize x.length := by
  have hj : i.2.2.1.length ≤ x.length :=
    (decoded_middle_list_length_le (decode_pair_fields hx).2).trans (length_afterFrame_le x)
  have hs : i.2.1.length ≤ x.length := decoded_middle_list_length_le hx
  have bound : ∀ {p : Bits} {n : ℕ}, bitDecode p = some n → p.length ≤ x.length →
      n.size ≤ x.length + 1 := by
    intro p n hp hlen
    rw [← Option.some.inj hp, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le p).trans (Nat.succ_le_succ hlen)
  have hm := bound (decode_pair_fields hx).1 (by have := length_frames x; omega)
  have hk := bound (decode_pair_fields (decode_pair_fields (decode_pair_fields
    (decode_pair_fields hx).2).2).2).2 (by
      iterate 4 refine (length_afterFrame_le _).trans ?_
      exact le_rfl)
  refine pair_bound (index_length hj) (pair_bound (index_length hs) (pair_bound
    (table_length hj hs σ fun j s => ?_) (table_length hj hs _ fun j s =>
      (Nat.size_le_size (a j s).isLt.le).trans hm)))
  have h : σ j s + 1 ≤ i.2.2.2.2 := Finset.sup_le_iff.mp (hb j) s (Finset.mem_univ _)
  exact (Nat.size_le_size (Nat.le_of_succ_le h)).trans hk

/-- **`OMPM|outtree; r_i; p_ij = 1|C_max` belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem multipurposeOpenShopOutTreeReleaseMakespan_mem_NP :
    multipurposeOpenShopOutTreeReleaseMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, spec⟩ := verifier
  refine ⟨certSize Polynomial.X, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none => simp [multipurposeOpenShopOutTreeReleaseMakespanDec, hx, spec]
  | some i =>
    simp only [multipurposeOpenShopOutTreeReleaseMakespanDec, hx, decide_eq_true_eq, spec]
    constructor
    · rintro ⟨hw, σ, a, h, hr, hb⟩
      refine ⟨bitEncode (witness i σ a), ?_, i, witness i σ a, rfl, bitDecode_bitEncode _,
        ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, (environment_iff i).mpr hw, schedule_complete h hr hb⟩
      simpa [certSize, tableSize, indexSize, pairSize, listSize] using witness_length hx σ a hb
    · rintro ⟨_, -, i', c, he, -, ⟨hj, hj'⟩, ⟨hs, hs'⟩, hw, h⟩
      obtain rfl := Option.some.inj he
      rw [hj', hs', ← hj, ← hs] at hw h
      exact ⟨(environment_iff _).mp hw, schedule_sound h⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespan
