/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCostsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# SEQUENCING WITH DEADLINES AND CHANGEOVER COSTS belongs to NP

The certificate lists start and finish times and cumulative charges in **task index order**.
The verifier checks that the supplied indices cover exactly the positions of the task list.
Repetitions are harmless: the sum check uses the charge vector, not the list of indices.

For each task we test whether some earlier task has a different compiler and no intervening
start. Only then is the arriving compiler's cost charged. Times and costs stay in binary;
the verifier never loops up to a deadline or the budget.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Instance := SequencingWithDeadlinesAndChangeoverCostsInstance

/-- Task count, indices, time intervals and cumulative charges. -/
private abbrev Cert := ℕ × List ℕ × List (ℕ × ℕ) × List ℕ

/-! ### Local conditions on decoded tasks -/

open Classical in
private noncomputable def charge (i : Instance) (σ : Fin i.1.2.length → ℕ)
    (t : Fin i.1.2.length) : ℕ :=
  if ∃ s, ChangeoverBefore i σ s t then changeoverCost i (i.1.2.get t).2.2 else 0

private def Valid (i : Instance) (T : Fin i.1.2.length → ℕ × ℕ) (R : Fin i.1.2.length → ℕ)
    (t : Fin i.1.2.length) : Prop :=
  let row := i.1.2.get t
  0 < row.1 ∧ 0 < row.2.1 ∧ row.2.2 < i.1.1.length ∧
  (T t).1 + row.1 = (T t).2 ∧ (T t).2 ≤ row.2.1 ∧
  (∀ s, ((T s).1 = (T t).1 → s = t) ∧ ((T s).1 < (T t).1 → (T s).2 ≤ (T t).1)) ∧
  Fin.cons (α := fun _ => ℕ) 0 R t.castSucc + charge i (fun s => (T s).1) t = R t ∧ R t ≤ i.2

private theorem valid_sound {i : Instance} {T : Fin i.1.2.length → ℕ × ℕ}
    {R : Fin i.1.2.length → ℕ} (h : ∀ t, Valid i T R t) :
    WellFormed i ∧ SequencingWithDeadlinesAndChangeoverCostsFeasible i := by
  let σ := fun t => (T t).1
  have hd (t) := (h t).2.2.2
  refine ⟨?_, σ, ⟨fun s t he => ((hd t).2.2.1 s).1 he, fun t s hst => ?_⟩, fun t => ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hw := h ⟨k, hk⟩
    exact ⟨hw.1, hw.2.1, hw.2.2.1⟩
  · exact (hd s).1.le.trans (((hd t).2.2.1 s).2 hst)
  · exact (hd t).1.le.trans (hd t).2.1
  · have hp (j : Fin (i.1.2.length + 1)) :
        Fin.partialSum (charge i σ) j = Fin.cons (α := fun _ => ℕ) 0 R j ∧
          Fin.cons (α := fun _ => ℕ) 0 R j ≤ i.2 := by
      induction j using Fin.inductionOn with
      | zero => simp
      | succ j ih =>
        rw [Fin.partialSum_succ, ih.1, Fin.cons_succ]
        exact (hd j).2.2.2
    have hb := (hp (Fin.last _)).1.le.trans (hp (Fin.last _)).2
    rw [Fin.partialSum, Fin.val_last, List.take_of_length_le (by simp), List.sum_ofFn] at hb
    exact hb

private theorem running_le {i : Instance} {σ : Fin i.1.2.length → ℕ}
    (h : totalChangeoverCost i σ ≤ i.2) (j : Fin (i.1.2.length + 1)) :
    Fin.partialSum (charge i σ) j ≤ i.2 := by
  have hs := List.sum_take_add_sum_drop (List.ofFn (charge i σ)) j.val
  rw [List.sum_ofFn] at hs
  exact (Nat.le_add_right _ _).trans (hs.le.trans h)

private theorem valid_complete {i : Instance} (hw : WellFormed i)
    (hf : SequencingWithDeadlinesAndChangeoverCostsFeasible i) :
    ∃ T R, ∀ t, Valid i T R t := by
  obtain ⟨σ, hs, hd, hc⟩ := hf
  refine ⟨fun t => (σ t, σ t + (i.1.2.get t).1),
    fun t => Fin.partialSum (charge i σ) t.succ, fun t => ?_⟩
  obtain ⟨hl, hd', hk⟩ := hw _ (List.get_mem i.1.2 t)
  refine ⟨hl, hd', hk, rfl, hd t, fun s => ⟨fun he => hs.1 he, hs.2 t s⟩, ?_,
    running_le hc _⟩
  have he : Fin.cons (α := fun _ => ℕ) 0
      (fun s : Fin i.1.2.length => Fin.partialSum (charge i σ) s.succ) =
      Fin.partialSum (charge i σ) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [he]
  exact (Fin.partialSum_succ _ _).symm

/-! ### The verifier on decoded lists -/

private def taskOk (i : Instance) (L : List ℕ) (A : List (ℕ × ℕ)) (B : List ℕ) (j : ℕ) : Bool :=
  let row := fun k => i.1.2.getD k (0, 0, 0)
  let time := fun k => A.getD k (0, 0)
  let start := fun k => (time k).1
  let switches := L.any fun k =>
    decide (start k < start j) &&
      (L.all fun l => !(decide (start k < start l) && decide (start l < start j))) &&
      !decide ((row k).2.2 = (row j).2.2)
  let cost := if switches then i.1.1.getD (row j).2.2 0 else 0
  decide (0 < (row j).1) && decide (0 < (row j).2.1) && decide ((row j).2.2 < i.1.1.length) &&
    decide (start j + (row j).1 = (time j).2) && decide ((time j).2 ≤ (row j).2.1) &&
    (L.all fun k => (!decide (start k = start j) || decide (k = j)) &&
      (!decide (start k < start j) || decide ((time k).2 ≤ start j))) &&
    decide ((0 :: B).getD j 0 + cost = B.getD j 0) && decide (B.getD j 0 ≤ i.2)

private def check (z : Instance × Cert) : Bool :=
  let n := z.1.1.2.length
  let L := z.2.2.1
  let A := z.2.2.2.1
  let B := z.2.2.2.2
  decide (z.2.1 = n) && decide (A.length = n) && decide (B.length = n) &&
    (L.all fun j => decide (j < n)) && ((List.range n).all fun j => decide (j ∈ L)) &&
    L.all (taskOk z.1 L A B)

-- The bit-string entry point used by the examples, as in `mem_NP_of_polyRaw`.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (delimit q.1 ++ q.2)).elim false check

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw check := by
  unfold check taskOk
  dsimp only
  fun_prop

private theorem taskOk_iff {i : Instance} {L : List ℕ} (hL : ∀ j, j ∈ L ↔ j < i.1.2.length)
    (T : Fin i.1.2.length → ℕ × ℕ) (R : Fin i.1.2.length → ℕ) (t : Fin i.1.2.length) :
    taskOk i L (List.ofFn T) (List.ofFn R) t = true ↔ Valid i T R t := by
  have ex (p : ℕ → Bool) : L.any p = true ↔ ∃ s : Fin i.1.2.length, p s = true := by
    simp only [List.any_eq_true, hL, ← exists_prop, Nat.exists_lt_iff_fin]
  have row (s : Fin i.1.2.length) : i.1.2.getD s (0, 0, 0) = i.1.2.get s :=
    List.getD_eq_getElem _ _ s.isLt
  have time (s : Fin i.1.2.length) : (List.ofFn T).getD s (0, 0) = T s := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have post : (List.ofFn R).getD t 0 = R t := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have pre : (0 :: List.ofFn R).getD t 0 = Fin.cons (α := fun _ => ℕ) 0 R t.castSucc := by
    rw [← List.ofFn_cons, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rfl
  simp only [taskOk, Valid, ex, List.all_eq_true, hL, Nat.forall_lt_iff_fin, row, time, post,
    pre, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    decide_eq_true_eq, Fin.val_inj, ← imp_iff_not_or, and_assoc, charge, ChangeoverBefore,
    changeoverCost]
  -- The executable switch test and `charge` use different decision procedures.
  congr!
  exact congrArg (fun d => @ite ℕ _ d) (Subsingleton.elim _ _)

private theorem check_iff {i : Instance} {m : ℕ} {L : List ℕ} {A : List (ℕ × ℕ)} {B : List ℕ} :
    check (i, m, L, A, B) = true ↔ m = i.1.2.length ∧ (∀ j, j ∈ L ↔ j < i.1.2.length) ∧
      ∃ T R, A = List.ofFn T ∧ B = List.ofFn R ∧ ∀ t, Valid i T R t := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    and_assoc]
  constructor
  · rintro ⟨hm, hA, hB, hl, hr, hall⟩
    have hL (j) : j ∈ L ↔ j < i.1.2.length := ⟨hl j, hr j⟩
    have rep {α : Type} (l : List α) (hl : l.length = i.1.2.length) :
        ∃ f : Fin i.1.2.length → α, l = List.ofFn f :=
      ⟨_, (List.ofFn_get l).symm.trans (List.ofFn_congr hl l.get)⟩
    obtain ⟨T, rfl⟩ := rep A hA
    obtain ⟨R, rfl⟩ := rep B hB
    exact ⟨hm, hL, T, R, rfl, rfl, fun t => (taskOk_iff hL T R t).1 (hall t (hr t t.isLt))⟩
  · rintro ⟨hm, hL, T, R, rfl, rfl, hv⟩
    exact ⟨hm, List.length_ofFn, List.length_ofFn, fun j => (hL j).1, fun j => (hL j).2,
      fun j hj => (taskOk_iff hL T R ⟨j, (hL j).1 hj⟩).2 (hv _)⟩

/-! ### Polynomial certificate size and membership -/

open PolyRaw in
/-- If the intervals and cumulative charges satisfy the local conditions at every task, the
witness listing each index once has encoded length at most $32(n+1)^2$, where $n$ is the
encoded length of the instance. -/
private theorem witness_size {i : Instance} {T : Fin i.1.2.length → ℕ × ℕ}
    {R : Fin i.1.2.length → ℕ} (hv : ∀ t, Valid i T R t) :
    (bitEncode (i.1.2.length, List.range i.1.2.length, List.ofFn T, List.ofFn R)).length ≤
      32 * ((bitEncode i).length + 1) ^ 2 := by
  let n := (bitEncode i).length
  have ht := (length_encode_snd_le i.1).trans (length_encode_fst_le i)
  have hn : i.1.2.length ≤ n := (length_le_encode_list _).trans ht
  have hN : (bitEncode i.1.2.length).length ≤ n := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr (hn.trans_lt Nat.lt_two_pow_self)
  have hL := length_encode_list_le (List.range i.1.2.length) n fun _ ha =>
    (length_encode_nat_mono (List.mem_range.mp ha).le).trans hN
  have hA := length_encode_list_le (List.ofFn T) (3 * n + 1) fun a ha => by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨_, _, _, he, hd, _⟩ := hv t
    have hrow := (length_encode_mem_le (List.get_mem i.1.2 t)).trans ht
    have hD := (length_encode_fst_le (i.1.2.get t).2).trans
      ((length_encode_snd_le _).trans hrow)
    have hfinish : (bitEncode (T t).2).length ≤ n := (length_encode_nat_mono hd).trans hD
    have hstart := (length_encode_nat_mono ((Nat.le_add_right _ _).trans he.le)).trans hfinish
    rw [length_encode_prod]
    omega
  have hB := length_encode_list_le (List.ofFn R) n fun _ hb => by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hb
    exact (length_encode_nat_mono (hv t).2.2.2.2.2.2.2).trans (length_encode_snd_le i)
  rw [List.length_range] at hL
  rw [List.length_ofFn] at hA hB
  change _ ≤ 32 * (n + 1) ^ 2
  rw [length_encode_prod, length_encode_prod, length_encode_prod]
  have h₁ := Nat.mul_le_mul_right (2 * n + 1) hn
  have h₂ := Nat.mul_le_mul_right (2 * (3 * n + 1) + 1) hn
  nlinarith

/-- **SEQUENCING WITH DEADLINES AND CHANGEOVER COSTS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem sequencingWithDeadlinesAndChangeoverCosts_mem_NP :
    sequencingWithDeadlinesAndChangeoverCostsDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have cl := polyCanonical_list c
  have dl := polyDecodable_list d
  have cp := polyCanonical_prod c c
  have dp := polyDecodable_prod d d
  refine mem_NP_of_polyRaw (P := fun i : Instance =>
    WellFormed i ∧ SequencingWithDeadlinesAndChangeoverCostsFeasible i)
    (polyCanonical_prod (polyCanonical_prod cl (polyCanonical_list (polyCanonical_prod c cp))) c)
    (polyDecodable_prod (polyDecodable_prod dl (polyDecodable_list (polyDecodable_prod d dp))) d)
    (polyCanonical_prod c (polyCanonical_prod cl (polyCanonical_prod (polyCanonical_list cp) cl)))
    (polyDecodable_prod d (polyDecodable_prod dl (polyDecodable_prod (polyDecodable_list dp) dl)))
    ?_ polyCheck ?_ (Polynomial.C 32 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := Instance) x <;>
      simp [sequencingWithDeadlinesAndChangeoverCostsDec, hx]
  · rintro i ⟨m, L, A, B⟩ h
    obtain ⟨_, _, T, R, _, _, hv⟩ := check_iff.mp h
    exact valid_sound hv
  · rintro i ⟨hw, hf⟩
    obtain ⟨T, R, hv⟩ := valid_complete hw hf
    exact ⟨(i.1.2.length, List.range i.1.2.length, List.ofFn T, List.ofFn R),
      check_iff.mpr ⟨rfl, fun _ => List.mem_range, T, R, rfl, rfl, hv⟩,
      by simpa using witness_size hv⟩

end MetaMathlibExt.Complexity.NPComplete.SequencingWithDeadlinesAndChangeoverCosts
