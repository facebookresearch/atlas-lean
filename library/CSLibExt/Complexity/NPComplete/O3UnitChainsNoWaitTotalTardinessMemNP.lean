/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP membership for three-machine no-wait open shop with chains and total tardiness

The certificate supplies a table of job times and suffix sums, and a list of binary
indices. Checking closure under successor up to each input list's length lets the verifier
check all pairs of positions, including distinct occurrences of equal arcs. Strict increase
of the start time on arcs rules out cycles. In a schedule within budget, each job finishes
by its due date plus the budget. This gives a quadratic bound on the encoded length of the
certificate we construct from such a schedule, without first removing idle time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardiness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed)
open O3UnitChainsNoWaitLateJobs (IsNoWaitSchedule)

/-! ### Checking the decoded certificate -/

private abbrev Table := List (List ℕ)

-- The list need not be sorted or free of duplicates. Require the final successor `n` too.
private def pairs (n : ℕ) (l : List ℕ) (p : ℕ → ℕ → Bool) : Bool :=
  decide (0 ∈ l) && l.all fun i => !decide (i < n) ||
    (decide (i + 1 ∈ l) && l.all fun j => !decide (j < n) || p i j)

private theorem pairs_iff (n : ℕ) (l : List ℕ) (p : ℕ → ℕ → Bool) :
    pairs n l p = true ↔ (∀ i ≤ n, i ∈ l) ∧ ∀ i j : Fin n, p i j = true := by
  simp only [pairs, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, ← imp_iff_not_or]
  constructor
  · rintro ⟨hz, hs⟩
    have cover (i : ℕ) (hi : i ≤ n) : i ∈ l := by
      induction i with
      | zero => exact hz
      | succ i ih => exact (hs i (ih (by omega)) hi).1
    exact ⟨cover, fun i j => (hs i (cover i i.isLt.le) i.isLt).2 j (cover j j.isLt.le) j.isLt⟩
  · rintro ⟨cover, hp⟩
    exact ⟨cover 0 (Nat.zero_le _), fun i _ hi =>
      ⟨cover (i + 1) hi, fun j _ hj => hp ⟨i, hi⟩ ⟨j, hj⟩⟩⟩

-- Each row has the job start, three machine times, completion, a tardiness allowance,
-- the due date plus that allowance, and the sum of allowances from this row onwards.
-- Missing fields read as zero; soundness only needs the numbers the checks actually see.
private def cell (w : Table) (i k : ℕ) := (w.getD i []).getD k 0

private abbrev jobTest (w : Table) (i j due : ℕ) : Prop :=
  cell w i 0 + 3 = cell w i 4 ∧ due + cell w i 5 = cell w i 6 ∧
  cell w i 4 ≤ cell w i 6 ∧ cell w i 5 + cell w (i + 1) 7 = cell w i 7 ∧
  ∀ k : Fin 3, cell w i 0 ≤ cell w i (k.val + 1) ∧ cell w i (k.val + 1) < cell w i 4 ∧
    (i = j ∨ cell w i (k.val + 1) ≠ cell w j (k.val + 1)) ∧
    ∀ l : Fin 3, k = l ∨ cell w i (k.val + 1) ≠ cell w i (l.val + 1)

private abbrev arcTest (n : ℕ) (w : Table) (i j : ℕ) (u v : ℕ × ℕ) : Prop :=
  u.1 < n ∧ u.2 < n ∧ cell w u.1 4 ≤ cell w u.2 0 ∧
    (i = j ∨ (u.1 ≠ v.1 ∧ u.2 ≠ v.2))

private def Jobs (d : List ℕ) (w : Table) : Prop :=
  ∀ i j : Fin d.length, jobTest w i j (d.get i)

private def Arcs (n : ℕ) (a : List (ℕ × ℕ)) (w : Table) : Prop :=
  ∀ i j : Fin a.length, arcTest n w i j (a.get i) (a.get j)

private def verify (q : F3UnitChainsLateJobsInstance × (List ℕ × Table)) : Bool :=
  let d := q.1.1
  let a := q.1.2.1
  let l := q.2.1
  let w := q.2.2
  decide (cell w 0 7 ≤ q.1.2.2) &&
    (pairs d.length l (fun i j => decide (jobTest w i j (d.getD i 0))) &&
     pairs a.length l (fun i j => decide (arcTest d.length w i j (a.getD i (0, 0))
       (a.getD j (0, 0)))))

private theorem verify_iff (d : List ℕ) (a : List (ℕ × ℕ)) (K : ℕ) (l : List ℕ) (w : Table) :
    verify ((d, a, K), (l, w)) = true ↔ cell w 0 7 ≤ K ∧
      ((∀ i ≤ d.length, i ∈ l) ∧ Jobs d w) ∧ ((∀ i ≤ a.length, i ∈ l) ∧ Arcs d.length a w) := by
  simp [verify, pairs_iff, Jobs, Arcs, List.get_eq_getElem]

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  simp only [pairs, jobTest, arcTest, cell, Fin.forall_fin_succ, Fin.forall_fin_zero,
    and_true, lt_iff_not_ge, Bool.decide_and, Bool.decide_or, ne_eq, decide_not]
  fun_prop

-- The suffix identity is also the induction step for the soundness bound.
private def suffix {n : ℕ} (f : Fin n → ℕ) (m : ℕ) :=
  ∑ j, if m ≤ j.val then f j else 0

private theorem suffix_step {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    suffix f i = f i + suffix f (i.val + 1) := by
  have he : f i = ∑ j, if j = i then f j else 0 := by simp
  unfold suffix
  conv_rhs => lhs; rw [he]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

private theorem suffix_end {n : ℕ} (f : Fin n → ℕ) : suffix f n = 0 := by
  simp [suffix, Nat.not_le.mpr (Fin.isLt _)]

private theorem sound {d : List ℕ} {a : List (ℕ × ℕ)} {K : ℕ} {w : Table}
    (hb : cell w 0 7 ≤ K) (hj : Jobs d w) (ha : Arcs d.length a w) :
    WellFormed (d, a, K) ∧ O3UnitChainsNoWaitTotalTardinessFeasible (d, a, K) := by
  have edge (e : ℕ × ℕ) (h : e ∈ a) : e.1 < d.length ∧ e.2 < d.length ∧
      cell w e.1 4 ≤ cell w e.2 0 := by
    obtain ⟨i, rfl⟩ := List.get_of_mem h
    exact ⟨(ha i i).1, (ha i i).2.1, (ha i i).2.2.1⟩
  have uniq (i j : Fin a.length) (h : (a.get i).1 = (a.get j).1 ∨ (a.get i).2 = (a.get j).2) :
      i = j := Fin.ext ((ha i j).2.2.2.resolve_right (fun t => h.elim t.1 t.2))
  constructor
  · refine ⟨List.nodup_iff_injective_get.mpr (fun i j h => uniq i j (.inl (congrArg Prod.fst h))),
      fun e h => ⟨(edge e h).1, (edge e h).2.1⟩, ?_, ?_, ?_⟩
    · intro e he t ht h
      obtain ⟨i, rfl⟩ := List.get_of_mem he
      obtain ⟨j, rfl⟩ := List.get_of_mem ht
      exact congrArg a.get (uniq i j (.inl h))
    · intro e he t ht h
      obtain ⟨i, rfl⟩ := List.get_of_mem he
      obtain ⟨j, rfl⟩ := List.get_of_mem ht
      exact congrArg a.get (uniq i j (.inr h))
    · have inc {i j : ℕ} (h : Relation.TransGen (fun x y => (x, y) ∈ a) i j) :
          cell w i 0 < cell w j 0 := by
        induction h using Relation.TransGen.trans_induction_on with
        | single h =>
          obtain ⟨hi, -, he⟩ := edge _ h
          have hc := (hj ⟨_, hi⟩ ⟨_, hi⟩).1
          dsimp at he hc
          omega
        | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact fun i h => (lt_irrefl _) (inc h)
  · refine ⟨fun i => cell w i 0, fun k i => cell w i (k.val + 1), ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · exact fun k i j h => Fin.ext (((hj i j).2.2.2.2 k).2.2.1.resolve_right (fun hn => hn h))
    · exact fun i k l h => (((hj i i).2.2.2.2 k).2.2.2 l).resolve_right (fun hn => hn h)
    · intro i j h k l
      exact (((hj i i).2.2.2.2 k).2.1).trans_le
        ((edge (i.val, j.val) h).2.2.trans ((hj j j).2.2.2.2 l).1)
    · intro k i
      exact ⟨((hj i i).2.2.2.2 k).1, (hj i i).1.symm ▸ ((hj i i).2.2.2.2 k).2.1⟩
    · let f := fun i : Fin d.length => cell w i 0 + 3 - d.get i
      have hsum (m : ℕ) (hm : m ≤ d.length) : suffix f m ≤ cell w m 7 := by
        induction hm using Nat.decreasingInduction with
        | self => rw [suffix_end]; exact Nat.zero_le _
        | of_succ m hm ih =>
          let i : Fin d.length := ⟨m, hm⟩
          rw [suffix_step f i]
          obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hj i i
          dsimp [f, i] at *
          omega
      simpa [suffix, f] using (hsum 0 (Nat.zero_le _)).trans hb

/-! ### Constructing the certificate -/

private def delay (d : List ℕ) (S : Fin d.length → ℕ) (i : Fin d.length) :=
  S i + 3 - d.get i

private def row (d : List ℕ) (S : Fin d.length → ℕ) (σ : Fin 3 → Fin d.length → ℕ)
    (i : Fin d.length) : List ℕ :=
  [S i, σ 0 i, σ 1 i, σ 2 i, S i + 3, delay d S i, d.get i + delay d S i, suffix (delay d S) i]

private def table (d : List ℕ) (S : Fin d.length → ℕ) (σ : Fin 3 → Fin d.length → ℕ) :=
  List.ofFn (row d S σ)

private theorem read_row {d : List ℕ} (S : Fin d.length → ℕ) (σ : Fin 3 → Fin d.length → ℕ)
    (i : Fin d.length) (k : ℕ) : cell (table d S σ) i k = (row d S σ i).getD k 0 := by
  unfold cell table
  rw [List.getD_eq_getElem _ [] (by simp), List.getElem_ofFn]

private theorem read_op {d : List ℕ} (S : Fin d.length → ℕ) (σ : Fin 3 → Fin d.length → ℕ)
    (i : Fin d.length) (k : Fin 3) : cell (table d S σ) i (k.val + 1) = σ k i := by
  rw [read_row S σ i]
  fin_cases k <;> rfl

private theorem read_suffix {d : List ℕ} (S : Fin d.length → ℕ) (σ : Fin 3 → Fin d.length → ℕ)
    (m : ℕ) (hm : m ≤ d.length) : cell (table d S σ) m 7 = suffix (delay d S) m := by
  rcases hm.eq_or_lt with rfl | h
  · simp [cell, table, suffix_end]
  · rw [read_row S σ ⟨m, h⟩]
    rfl

private theorem jobs_of_schedule {d : List ℕ} {a : List (ℕ × ℕ)}
    {S : Fin d.length → ℕ} {σ : Fin 3 → Fin d.length → ℕ}
    (hs : IsNoWaitSchedule 3 d.length a S σ) : Jobs d (table d S σ) := by
  intro i j
  unfold jobTest
  rw [read_suffix S σ (i.val + 1) i.isLt, read_suffix S σ i i.isLt.le,
    read_row S σ i 0, read_row S σ i 4, read_row S σ i 5, read_row S σ i 6]
  refine ⟨rfl, rfl, ?_, (suffix_step (delay d S) i).symm, ?_⟩
  · change S i + 3 ≤ d.get i + (S i + 3 - d.get i)
    omega
  · intro k
    rw [read_op S σ i k, read_op S σ j k]
    refine ⟨(hs.2 k i).1, (hs.2 k i).2,
      or_iff_not_imp_left.mpr fun h => (hs.1.1 k).ne (Fin.val_ne_iff.mp h), ?_⟩
    intro l
    rw [read_op S σ i l]
    exact or_iff_not_imp_left.mpr fun h => (hs.1.2.1 i).ne h

-- Three distinct operation times in the window fill it, including both endpoints.
private theorem hits {n : ℕ} {a : List (ℕ × ℕ)} {S : Fin n → ℕ} {σ : Fin 3 → Fin n → ℕ}
    (hs : IsNoWaitSchedule 3 n a S σ) (i : Fin n) (t : ℕ) (h : S i ≤ t) (h' : t < S i + 3) :
    ∃ k, σ k i = t := by
  have h₀ := hs.2 0 i
  have h₁ := hs.2 1 i
  have h₂ := hs.2 2 i
  have h₀₁ : σ 0 i ≠ σ 1 i := (hs.1.2.1 i).ne (by decide)
  have h₀₂ : σ 0 i ≠ σ 2 i := (hs.1.2.1 i).ne (by decide)
  have h₁₂ : σ 1 i ≠ σ 2 i := (hs.1.2.1 i).ne (by decide)
  by_cases e : σ 0 i = t
  · exact ⟨0, e⟩
  by_cases e' : σ 1 i = t
  · exact ⟨1, e'⟩
  exact ⟨2, by omega⟩

private theorem arcs_of_schedule {d : List ℕ} {a : List (ℕ × ℕ)}
    {S : Fin d.length → ℕ} {σ : Fin 3 → Fin d.length → ℕ}
    (hw : F3UnitChainsLateJobs.ChainsWellFormed d.length a)
    (hs : IsNoWaitSchedule 3 d.length a S σ) : Arcs d.length a (table d S σ) := by
  intro i j
  obtain ⟨hu, hv⟩ := hw.2.1 _ (a.get_mem i)
  refine ⟨hu, hv, ?_, or_iff_not_imp_left.mpr fun hij => ?_⟩
  · let u : Fin d.length := ⟨_, hu⟩
    let v : Fin d.length := ⟨_, hv⟩
    obtain ⟨k, hk⟩ := hits hs u (S u + 2) (by omega) (by omega)
    obtain ⟨l, hl⟩ := hits hs v (S v) le_rfl (by omega)
    have hp := hs.1.2.2 u v (a.get_mem i) k l
    rw [read_row S σ u 4, read_row S σ v 0]
    change S u + 3 ≤ S v
    omega
  · have hne := (List.nodup_iff_injective_get.mp hw.1).ne (Fin.val_ne_iff.mp hij)
    exact ⟨fun h => hne (hw.2.2.1 _ (a.get_mem i) _ (a.get_mem j) h),
      fun h => hne (hw.2.2.2.1 _ (a.get_mem i) _ (a.get_mem j) h)⟩

/-! ### Size of the constructed witness relative to the canonical instance -/

private theorem row_bound {d : List ℕ} {a : List (ℕ × ℕ)} {K : ℕ}
    {S : Fin d.length → ℕ} {σ : Fin 3 → Fin d.length → ℕ}
    (hs : IsNoWaitSchedule 3 d.length a S σ) (ht : ∑ i, delay d S i ≤ K) (i : Fin d.length) :
    (bitEncode (row d S σ i)).length ≤ 8 * (2 * (bitEncode (d, a, K)).length + 1) := by
  have hd := PolyRaw.length_encode_mem_le (d.get_mem i)
  have hdk := PolyRaw.length_encode_add_le (d.get i) K
  have ht' := (Finset.single_le_sum (f := delay d S) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans ht
  have hsum : suffix (delay d S) i ≤ K := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) ht
    split <;> simp
  have h₀ := (hs.2 0 i).2
  have h₁ := (hs.2 1 i).2
  have h₂ := (hs.2 2 i).2
  apply PolyRaw.length_encode_list_le (row d S σ i) (bitEncode (d, a, K)).length
  intro v hv
  refine (PolyRaw.length_encode_nat_mono (b := d.get i + K) ?_).trans ?_
  · have he : delay d S i = S i + 3 - d.get i := rfl
    simp only [row, List.mem_cons, List.not_mem_nil, or_false] at hv
    omega
  · simp only [PolyRaw.length_encode_prod]
    omega

private def certificate (m : ℕ) (w : Table) := (List.range (m + 1), w)

private theorem complete {d : List ℕ} {a : List (ℕ × ℕ)} {K : ℕ}
    {S : Fin d.length → ℕ} {σ : Fin 3 → Fin d.length → ℕ}
    (hw : WellFormed (d, a, K)) (hs : IsNoWaitSchedule 3 d.length a S σ)
    (ht : ∑ i, delay d S i ≤ K) :
    ∃ b, verify ((d, a, K), b) = true ∧
      (bitEncode b).length ≤ 50 * ((bitEncode (d, a, K)).length + 1) ^ 2 := by
  let m := (bitEncode (d, a, K)).length
  have hd : d.length ≤ m := (PolyRaw.length_le_encode_list d).trans
    (PolyRaw.length_encode_fst_le (d, a, K))
  have ha : a.length ≤ m := (PolyRaw.length_le_encode_list a).trans
    ((PolyRaw.length_encode_fst_le (a, K)).trans (PolyRaw.length_encode_snd_le (d, a, K)))
  refine ⟨certificate m (table d S σ), (verify_iff _ _ _ _ _).mpr ?_, ?_⟩
  · refine ⟨?_, ⟨fun i hi => List.mem_range.mpr (by omega), jobs_of_schedule hs⟩,
      fun i hi => List.mem_range.mpr (by omega), arcs_of_schedule hw hs⟩
    rw [read_suffix S σ 0 (Nat.zero_le _)]
    simpa [suffix, delay] using ht
  · have hl := bounded_nat_list_encode_length_le (List.range (m + 1)) (m + 1)
      (by simp) (fun _ h => List.mem_range.mp h)
    have ht' := PolyRaw.length_encode_list_le (table d S σ) (8 * (2 * m + 1)) (by
      intro r hr
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact row_bound hs ht i)
    rw [table, List.length_ofFn] at ht'
    change (bitEncode (certificate m (table d S σ))).length ≤ 50 * (m + 1) ^ 2
    simp only [certificate, PolyRaw.length_encode_prod, table]
    nlinarith

/-- **NO-WAIT OPEN SHOP `O3|p_ij=1;chains;no-wait|ΣT_i` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem o3UnitChainsNoWaitTotalTardiness_mem_NP :
    o3UnitChainsNoWaitTotalTardinessDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ O3UnitChainsNoWaitTotalTardinessFeasible i)
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
    ?_ polyVerify ?_ (Polynomial.C 50 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := F3UnitChainsLateJobsInstance) x <;>
      simp [o3UnitChainsNoWaitTotalTardinessDec, hx]
  · rintro ⟨d, a, K⟩ ⟨l, w⟩ h
    obtain ⟨hb, ⟨-, hj⟩, -, ha⟩ := (verify_iff d a K l w).mp h
    exact sound hb hj ha
  · rintro ⟨d, a, K⟩ ⟨hw, S, σ, hs, ht⟩
    simpa using complete hw hs ht

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitTotalTardiness
