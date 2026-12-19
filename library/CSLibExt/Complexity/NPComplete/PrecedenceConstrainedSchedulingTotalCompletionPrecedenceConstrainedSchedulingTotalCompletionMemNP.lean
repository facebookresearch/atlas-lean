/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat

/-!
# PRECEDENCE CONSTRAINED SCHEDULING with total completion time `P|prec;p_i=1|ΣC_i` belongs to NP

This module proves `precedenceConstrainedSchedulingTotalCompletion_mem_NP`.

A certificate lists, for each job `t`, its start time `σ(t)` and a row `(σ(t), s(t))` with a
machine `s(t) < m` among the jobs starting at `σ(t)`, every number in unary (a list of zeros).
The check `check` asks that the instance is well formed (unit lengths, `m > 0`, the pairs name
jobs and are transitive, `K > 0`; irreflexivity follows from the schedule), that the rows are
pairwise different, so that at most `m` jobs share a start time, that every listed pair `(t, t')`
has `σ(t) < σ(t')`, and that `Σ_t σ(t) + n ≤ K`. Unary numbers turn the sum and the comparisons
into concatenations and frame counts, so the check on raw bit strings `checkRaw` is built from the
polynomial-time loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and the
frame-multiplicity test of `Cslib.Complexity.PolynomialEncoding.FrameCount`.

A feasible schedule is first compressed: replacing each start time by its rank among all start
times keeps the sets of jobs running together and the precedence constraints and makes every start
time smaller than `n`, so the unary certificate is polynomially short.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletion

open MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedScheduling
  (PrecedenceConstrainedSchedulingInstance Task taskLength Prec running WellFormed)

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyPair polyAppend polyBlocks unframeBits
  marks blocks_frame)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- The certificate: the unary start times and the unary rows `(σ(t), s(t))`. -/
private abbrev Certificate := List (List ℕ) × List (List (List ℕ))

/-- A unary number: a list of zeros. -/
private def zeros (l : List ℕ) : Bool := l.all fun e => decide (e = 0)

/-- A pair names two of the `n` jobs. -/
private def arcOk (n : ℕ) (a : ℕ × ℕ) : Bool := decide (a.1 < n) && decide (a.2 < n)

/-- The pairs `a` and `a'` obey transitivity in `A`. -/
private def transOk (A : List (ℕ × ℕ)) (a a' : ℕ × ℕ) : Bool :=
  !decide (a.2 = a'.1) || A.any fun c => decide (c.1 = a.1) && decide (c.2 = a'.2)

/-- The well-formedness check, without irreflexivity. -/
private def wfOk (P : List ℕ) (b : ℕ) (A : List (ℕ × ℕ)) (K : ℕ) : Bool :=
  P.all (fun l => decide (l = 1)) && decide (0 < b) && A.all (arcOk P.length) &&
    A.all (fun a => A.all (transOk A a)) && decide (0 < K)

/-- The row `r` of a job with unary start `s` is `(s, slot)` with a unary machine slot below the
number `b` of machines. -/
private def rowOk (b : ℕ) (s : List ℕ) (r : List (List ℕ)) : Bool :=
  zeros s && (decide (r.length = 2) && (r.all zeros &&
    (decide ((r.headD []).length = s.length) && decide ((r.tail.headD []).length < b))))

/-- The pair `a` is obeyed by the unary start times `S`. -/
private def precOk (S : List (List ℕ)) (a : ℕ × ℕ) : Bool :=
  decide ((S.getD a.1 []).length < (S.getD a.2 []).length)

/-- The check of a certificate `(S, R)` against an instance `(P, b, A, K)`. -/
private def check (P : List ℕ) (b : ℕ) (A : List (ℕ × ℕ)) (K : ℕ) (S : List (List ℕ))
    (R : List (List (List ℕ))) : Bool :=
  wfOk P b A K &&
    ((decide (P.length = S.length) &&
        (decide (S.length = R.length) && (S.zip R).all fun p => rowOk b p.1 p.2)) &&
      ((decide (R.map (List.map List.length)).Nodup && A.all (precOk S)) &&
        decide ((S.map List.length).sum + P.length ≤ K)))

private theorem getD_mem {α : Type} {l : List α} {k : ℕ} (d : α) (h : k < l.length) :
    l.getD k d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

private theorem row_of {b : ℕ} {S : List (List ℕ)} {R : List (List (List ℕ))}
    (hSR : S.length = R.length) (hrows : ∀ p ∈ S.zip R, rowOk b p.1 p.2 = true) {j : ℕ}
    (hj : j < R.length) : rowOk b (S.getD j []) (R.getD j []) = true := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
  exact hrows (S[j], R[j]) (List.mem_iff_getElem.mpr ⟨j, by simp; omega, by simp⟩)

private theorem rowOk_iff {b : ℕ} {s : List ℕ} {r : List (List ℕ)} :
    rowOk b s r = true ↔ (∀ e ∈ s, e = 0) ∧ r.length = 2 ∧ (∀ t ∈ r, ∀ e ∈ t, e = 0) ∧
      (r.headD []).length = s.length ∧ (r.tail.headD []).length < b := by
  simp [rowOk, zeros]

private theorem nodup_getD {α β : Type} {l : List α} {f : α → β} (h : (l.map f).Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (d : α)
    (e : f (l.getD i d) = f (l.getD j d)) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at e
  have hi' : i < (l.map f).length := by simpa using hi
  have hj' : j < (l.map f).length := by simpa using hj
  have he : (l.map f)[i] = (l.map f)[j] := by simpa using e
  exact (List.Nodup.getElem_inj_iff h).mp he

private theorem sum_getD (f : List ℕ → ℕ) : ∀ (L : List (List ℕ)) (n : ℕ), L.length = n →
    ∑ j : Fin n, f (L.getD j []) = (L.map f).sum
  | [], 0, _ => by simp
  | [], _ + 1, h => by simp at h
  | _ :: _, 0, h => by simp at h
  | l :: L, n + 1, h => by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
      List.map_cons, List.sum_cons]
    rw [sum_getD f L n (by simpa using h)]

private theorem map_length_two {r : List (List ℕ)} (h : r.length = 2) :
    r.map List.length = [(r.headD []).length, (r.tail.headD []).length] := by
  match r, h with
  | [_, _], _ => rfl

private theorem taskLength_eq {P : List ℕ} {b : ℕ} {A : List (ℕ × ℕ)} {K : ℕ}
    (h : ∀ l ∈ P, l = 1) (t : Task (P, b, A, K)) : taskLength (P, b, A, K) t = 1 :=
  h _ (List.get_mem _ _)

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {P : List ℕ} {b : ℕ} {A : List (ℕ × ℕ)} {K : ℕ}
    {S : List (List ℕ)} {R : List (List (List ℕ))} (h : check P b A K S R = true) :
    WellFormed (P, b, A, K) ∧
      PrecedenceConstrainedSchedulingTotalCompletionFeasible (P, b, A, K) := by
  simp only [check, wfOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, ⟨h7, h8, h9⟩, ⟨h10, h11⟩, h12⟩ := h
  simp only [decide_eq_true_eq] at h2 h5 h7 h8 h10 h12
  simp only [List.all_eq_true, decide_eq_true_eq] at h1 h9 h11
  simp only [List.all_eq_true] at h3
  simp only [List.all_eq_true, transOk, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h4
  have harcs : ∀ a ∈ A, a.1 < P.length ∧ a.2 < P.length :=
    fun a ha => by simpa [arcOk] using h3 a ha
  have hlen : ∀ t : Task (P, b, A, K), taskLength (P, b, A, K) t = 1 := taskLength_eq h1
  have hrow : ∀ j : Fin P.length, rowOk b (S.getD j []) (R.getD j []) = true :=
    fun j => row_of h8 h9 (by have := j.isLt; omega)
  have hprec : ∀ t t' : Task (P, b, A, K), Prec (P, b, A, K) t t' →
      (S.getD t []).length < (S.getD t' []).length := fun t t' htt => by
    simpa [precOk] using h11 _ htt
  have hlenR : ∀ j : Fin P.length, (R.getD j []).map List.length =
      [(S.getD j []).length, ((R.getD j []).tail.headD []).length] := by
    intro j
    obtain ⟨-, h2', -, h4', -⟩ := rowOk_iff.mp (hrow j)
    rw [map_length_two h2', h4']
  refine ⟨⟨h1, h2, harcs, { irrefl := ?_, trans := ?_ }, h5⟩,
    fun t => (S.getD t []).length, fun u => ?_, fun t t' htt => ?_, ?_⟩
  · intro t ht
    exact lt_irrefl _ (hprec t t ht)
  · intro x y z hxy hyz
    rcases h4 _ hxy _ hyz with hne | ⟨c, hc, hc1, hc2⟩
    · exact absurd rfl hne
    · change ((x : ℕ), (z : ℕ)) ∈ A
      rw [show ((x : ℕ), (z : ℕ)) = c from Prod.ext hc1.symm hc2.symm]
      exact hc
  · let sl : Task (P, b, A, K) → ℕ := fun t => ((R.getD t []).tail.headD []).length
    have hrun : ∀ t ∈ running (P, b, A, K) (fun t => (S.getD t []).length) u,
        (S.getD t []).length = u := by
      intro t ht
      simp only [running, Finset.mem_filter, Finset.mem_univ, true_and, hlen] at ht
      omega
    have hinj : Set.InjOn sl ↑(running (P, b, A, K) (fun t => (S.getD t []).length) u) := by
      intro t ht t' ht' hss
      have e : (R.getD t []).map List.length = (R.getD t' []).map List.length := by
        rw [hlenR t, hlenR t', hrun t ht, hrun t' ht']
        exact congrArg (fun v => [u, v]) hss
      have ht₁ : (t : ℕ) < P.length := t.isLt
      have ht₂ : (t' : ℕ) < P.length := t'.isLt
      exact Fin.ext (nodup_getD h10 (by omega) (by omega) [] e)
    rw [← Finset.card_image_of_injOn hinj]
    calc _ ≤ (Finset.range b).card := Finset.card_le_card fun v hv => by
          obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_range.mpr (rowOk_iff.mp (hrow t)).2.2.2.2
      _ = b := Finset.card_range b
  · rw [hlen]
    exact hprec t t' htt
  · calc ∑ t : Task (P, b, A, K), ((S.getD t []).length + taskLength (P, b, A, K) t)
        = ∑ t : Fin P.length, ((S.getD t []).length + 1) :=
          Finset.sum_congr rfl fun t _ => by rw [hlen]
      _ = (S.map List.length).sum + P.length := by
        rw [Finset.sum_add_distrib, sum_getD List.length S P.length h7.symm]
        simp
      _ ≤ K := h12

/-! ### Compressing a schedule -/

/-- The rank of `v` among the start times: the number of start times below `v`. -/
private def rank {n : ℕ} (σ : Fin n → ℕ) (v : ℕ) : ℕ :=
  ((Finset.univ.image σ).filter (· < v)).card

private theorem rank_lt {n : ℕ} (σ : Fin n → ℕ) {t : Fin n} {v : ℕ} (hv : σ t < v) :
    rank σ (σ t) < rank σ v := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset fun w hw => ?_).mpr ⟨σ t, ?_, ?_⟩
  · simp only [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, hw.2.trans hv⟩
  · simp [Finset.mem_filter, hv]
  · simp [Finset.mem_filter]

private theorem rank_le_self {n : ℕ} (σ : Fin n → ℕ) (v : ℕ) : rank σ v ≤ v := by
  calc rank σ v ≤ (Finset.range v).card := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_filter] at hx
        simpa using hx.2
    _ = v := Finset.card_range v

private theorem rank_lt_card {n : ℕ} (σ : Fin n → ℕ) (t : Fin n) : rank σ (σ t) < n := by
  calc rank σ (σ t) < (Finset.univ.image σ).card :=
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
          ⟨σ t, Finset.mem_image_of_mem σ (Finset.mem_univ t), by simp⟩)
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

private theorem rank_eq_iff {n : ℕ} (σ : Fin n → ℕ) (t t' : Fin n) :
    rank σ (σ t) = rank σ (σ t') ↔ σ t = σ t' := by
  constructor
  · intro h
    rcases lt_trichotomy (σ t) (σ t') with hab | hab | hab
    · exact absurd h (rank_lt σ hab).ne
    · exact hab
    · exact absurd h (rank_lt σ hab).ne'
  · intro h
    rw [h]

/-- The machine slot of job `t`: the number of earlier jobs with the same start time. -/
private def slot {n : ℕ} (τ : Fin n → ℕ) (t : Fin n) : ℕ :=
  (Finset.univ.filter fun t' => t' < t ∧ τ t' = τ t).card

private theorem slot_lt {n : ℕ} (τ : Fin n → ℕ) (t : Fin n) :
    slot τ t < (Finset.univ.filter fun t' => τ t' = τ t).card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset fun w hw => ?_).mpr ⟨t, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.2
  · simp
  · simp

private theorem slot_lt_of_lt {n : ℕ} (τ : Fin n → ℕ) {t t' : Fin n} (h : t < t')
    (e : τ t = τ t') : slot τ t < slot τ t' := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset fun w hw => ?_).mpr ⟨t, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1.trans h, hw.2.trans e⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h, e⟩
  · simp

private theorem slot_inj {n : ℕ} (τ : Fin n → ℕ) {t t' : Fin n} (e : τ t = τ t')
    (hs : slot τ t = slot τ t') : t = t' := by
  rcases lt_trichotomy t t' with h | h | h
  · exact absurd hs (slot_lt_of_lt τ h e).ne
  · exact h
  · exact absurd hs (slot_lt_of_lt τ h e.symm).ne'

/-! ### The certificate of a schedule -/

/-- The unary start times. -/
private def certS {n : ℕ} (τ : Fin n → ℕ) : List (List ℕ) :=
  List.ofFn fun t => List.replicate (τ t) 0

/-- The unary rows `(τ(t), slot(t))`. -/
private def certR {n : ℕ} (τ : Fin n → ℕ) : List (List (List ℕ)) :=
  List.ofFn fun t => [List.replicate (τ t) 0, List.replicate (slot τ t) 0]

private theorem mem_zip_ofFn {α β : Type} {n : ℕ} {f : Fin n → α} {g : Fin n → β} {p : α × β}
    (h : p ∈ (List.ofFn f).zip (List.ofFn g)) : ∃ j, p = (f j, g j) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  simp only [List.length_zip, List.length_ofFn, min_self] at hi
  exact ⟨⟨i, hi⟩, by simp⟩

/-- **Completeness.** A compressed schedule of a well-formed instance passes its certificate. -/
private theorem check_complete {P : List ℕ} {b : ℕ} {A : List (ℕ × ℕ)} {K : ℕ}
    (hw : WellFormed (P, b, A, K)) {τ : Fin P.length → ℕ}
    (hcap : ∀ t, (Finset.univ.filter fun t' => τ t' = τ t).card ≤ b)
    (hprec : ∀ a ∈ A, ∀ (h₁ : a.1 < P.length) (h₂ : a.2 < P.length),
      τ ⟨a.1, h₁⟩ < τ ⟨a.2, h₂⟩)
    (hK : ∑ t, τ t + P.length ≤ K) : check P b A K (certS τ) (certR τ) = true := by
  obtain ⟨h1, h2, harcs₀, hso, h5⟩ := hw
  have harcs : ∀ a ∈ A, a.1 < P.length ∧ a.2 < P.length := harcs₀
  have c1 : wfOk P b A K = true := by
    simp only [wfOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨h1, h2⟩, fun a ha => ?_⟩, fun a ha a' ha' => ?_⟩, h5⟩
    · simp [arcOk, (harcs a ha).1, (harcs a ha).2]
    · simp only [transOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      by_cases e : a.2 = a'.1
      · right
        refine ⟨(a.1, a'.2), ?_, rfl, rfl⟩
        exact hso.trans ⟨a.1, (harcs a ha).1⟩ ⟨a.2, (harcs a ha).2⟩ ⟨a'.2, (harcs a' ha').2⟩
          (show (a.1, a.2) ∈ A from ha) (show (a.2, a'.2) ∈ A by rw [e]; exact ha')
      · exact Or.inl e
  have c2 : decide (P.length = (certS τ).length) = true := by simp [certS]
  have c3 : decide ((certS τ).length = (certR τ).length) = true := by simp [certS, certR]
  have c4 : ((certS τ).zip (certR τ)).all (fun p => rowOk b p.1 p.2) = true := by
    refine List.all_eq_true.mpr fun p hp => ?_
    obtain ⟨j, rfl⟩ := mem_zip_ofFn hp
    rw [rowOk_iff]
    refine ⟨by simp, rfl, fun t ht => ?_, by simp, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp
    · simpa using (slot_lt τ j).trans_le (hcap j)
  have c5 : decide ((certR τ).map (List.map List.length)).Nodup = true := by
    refine decide_eq_true ?_
    simp only [certR, List.map_ofFn, Function.comp_def, List.map_cons, List.map_nil,
      List.length_replicate]
    refine List.nodup_ofFn.mpr fun j j' h => ?_
    simp only [List.cons.injEq, and_true] at h
    exact slot_inj τ h.1 h.2
  have c6 : A.all (precOk (certS τ)) = true := by
    refine List.all_eq_true.mpr fun a ha => ?_
    obtain ⟨h₁, h₂⟩ := harcs a ha
    have hl : (certS τ).length = P.length := by simp [certS]
    simp only [precOk, decide_eq_true_eq]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    simp only [certS, List.getElem_ofFn, List.length_replicate]
    exact hprec a ha h₁ h₂
  have c7 : decide (((certS τ).map List.length).sum + P.length ≤ K) = true := by
    refine decide_eq_true ?_
    have hS : ((certS τ).map List.length).sum = ∑ t, τ t := by
      simp [certS, List.map_ofFn, Function.comp_def, List.sum_ofFn]
    rw [hS]
    exact hK
  simp only [check, c1, c2, c3, c4, c5, c6, c7, Bool.and_self]

/-! ### Compressing a feasible schedule -/

/-- **Compression.** Ranking the start times of a feasible schedule keeps the sets of jobs that
start together and the precedence constraints, lowers every start time and bounds them by `n`. -/
private theorem compress {P : List ℕ} {b : ℕ} {A : List (ℕ × ℕ)} {K : ℕ}
    (hw : WellFormed (P, b, A, K)) {σ : Task (P, b, A, K) → ℕ}
    (hcap : ∀ u, (running (P, b, A, K) σ u).card ≤ b)
    (hprec : ∀ t t', Prec (P, b, A, K) t t' → σ t + taskLength (P, b, A, K) t ≤ σ t')
    (hK : ∑ t, (σ t + taskLength (P, b, A, K) t) ≤ K) :
    ∃ τ : Fin P.length → ℕ, (∀ t, (Finset.univ.filter fun t' => τ t' = τ t).card ≤ b) ∧
      (∀ a ∈ A, ∀ (h₁ : a.1 < P.length) (h₂ : a.2 < P.length), τ ⟨a.1, h₁⟩ < τ ⟨a.2, h₂⟩) ∧
      ∑ t, τ t + P.length ≤ K ∧ ∀ t, τ t < P.length := by
  have hlen : ∀ t : Task (P, b, A, K), taskLength (P, b, A, K) t = 1 := taskLength_eq hw.1
  refine ⟨fun t => rank σ (σ t), fun t => ?_, fun a ha h₁ h₂ => ?_, ?_,
    fun t => rank_lt_card σ t⟩
  · have e : (Finset.univ.filter fun t' => rank σ (σ t') = rank σ (σ t)) =
        running (P, b, A, K) σ (σ t) := by
      ext t'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rank_eq_iff, running, hlen]
      constructor
      · intro h
        omega
      · intro h
        omega
    rw [e]
    exact hcap _
  · have h := hprec ⟨a.1, h₁⟩ ⟨a.2, h₂⟩ (show (a.1, a.2) ∈ A from ha)
    rw [hlen] at h
    exact rank_lt σ (by omega)
  · have hs : ∑ t : Task (P, b, A, K), taskLength (P, b, A, K) t = P.length := by
      simp [hlen]
    calc ∑ t, rank σ (σ t) + P.length ≤ ∑ t, σ t + ∑ t, taskLength (P, b, A, K) t := by
          rw [hs]
          exact Nat.add_le_add_right (Finset.sum_le_sum fun t _ => rank_le_self σ _) _
      _ = ∑ t, (σ t + taskLength (P, b, A, K) t) := Finset.sum_add_distrib.symm
      _ ≤ K := hK

/-! ### The check on raw bit strings -/

private def zeroRaw (_ e : List Bool) : Bool := e.isEmpty

private def zerosRaw (s : List Bool) : Bool := allF zeroRaw [] s

private def zrowRaw (_ t : List Bool) : Bool := zerosRaw t

private def oneRaw (_ e : List Bool) : Bool := decide (decodeNat e = decodeNat [true])

private def arcOkRaw (P a : List Bool) : Bool :=
  frameLt (firstFrame a) P && frameLt (afterFrame a) P

/-- A pair `p` equal to the pair `k`, read on `delimit k ++ p`. -/
private def pairEqRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame k))

/-- One transitivity step, read on `delimit (delimit A ++ a) ++ q`. -/
private def transStepRaw (c q : List Bool) : Bool :=
  !decide (decodeNat (afterFrame (afterFrame c)) = decodeNat (firstFrame q)) ||
    anyF pairEqRaw (delimit (firstFrame (afterFrame c)) ++ afterFrame q) (firstFrame c)

private def transRowRaw (A a : List Bool) : Bool := allF transStepRaw (delimit A ++ a) A

/-- The well-formedness check on the raw fields `P`, `b`, `A`, `K`. -/
private def wfRaw (P B A K : List Bool) : Bool :=
  allF oneRaw [] P && !B.isEmpty && allF arcOkRaw P A && allF transRowRaw A A && !K.isEmpty

/-- A start `s` and a row `r`, read on the raw number `B` of machines. -/
private def rowOkRaw (B s r : List Bool) : Bool :=
  zerosRaw s && (frameCountEq [false, true] r && (allF zrowRaw [] r &&
    (decide (decodeNat (firstFrame r) = decodeNat s) &&
      !frameLt B (firstFrame (afterFrame r) ++ [false]))))

private def trueRaw (_ _ _ : List Bool) : Bool := true

/-- A precedence pair `a` obeyed by the unary start times `S`. -/
private def precRaw (S a : List Bool) : Bool :=
  decide (decodeNat (frameAt (firstFrame a) S) < decodeNat (frameAt (afterFrame a) S))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  wfRaw (firstFrame x) (firstFrame (afterFrame x)) (firstFrame (afterFrame (afterFrame x)))
      (afterFrame (afterFrame (afterFrame x))) &&
    ((all2 trueRaw [] (firstFrame x) (firstFrame w) &&
        all2 rowOkRaw (firstFrame (afterFrame x)) (firstFrame w) (afterFrame w)) &&
      ((Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (afterFrame w)
            [false, false] &&
          allF precRaw (firstFrame w) (firstFrame (afterFrame (afterFrame x)))) &&
        !frameLt (afterFrame (afterFrame (afterFrame x)))
          (unframeBits (firstFrame w) ++ marks [false] (firstFrame x))))

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PrecedenceConstrainedSchedulingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem pair_nat {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
    decodeNat (firstFrame p) = a.1 ∧ decodeNat (afterFrame p) = a.2 := by
  obtain ⟨h1, h2⟩ := decode_pair_fields (a := a.1) (b := a.2) h
  exact ⟨Option.some.inj h1, Option.some.inj h2⟩

private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧ x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decodePosNum_replicate (a : ℕ) :
    ((decodePosNum (List.replicate a false) : PosNum) : ℕ) = 2 ^ a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change ((PosNum.bit0 (decodePosNum (List.replicate a false)) : PosNum) : ℕ) = _
    rw [PosNum.cast_bit0, ih, pow_succ]
    ring

private theorem unary_strictMono : StrictMono fun a => decodeNat (List.replicate a false) := by
  have hs (a : ℕ) : decodeNat (List.replicate (a + 1) false) = 2 ^ (a + 1) := by
    rw [← decodePosNum_replicate]
    simp only [decodeNat, decodeNum, List.replicate_succ, List.cons_ne_nil, ↓reduceIte,
      PosNum.cast_to_num, Num.cast_pos]
  refine strictMono_nat_of_lt_succ fun a => ?_
  rw [hs a]
  cases a with
  | zero =>
    rw [List.replicate_zero, (decodeNat_eq_zero_iff []).mpr rfl]
    norm_num
  | succ a =>
    rw [hs a]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)

private theorem unary_lt (a b : ℕ) :
    decide (decodeNat (List.replicate a false) < decodeNat (List.replicate b false)) =
      decide (a < b) := by
  simp [unary_strictMono.lt_iff_lt]

private theorem unary_eq (a b : ℕ) :
    decide (decodeNat (List.replicate a false) = decodeNat (List.replicate b false)) =
      decide (a = b) := by
  simp [unary_strictMono.injective.eq_iff]

private theorem zerosRaw_eq {u : List Bool} {l : List ℕ} (h : bitDecode u = some l) :
    zerosRaw u = zeros l := by
  unfold zerosRaw zeros
  refine allF_decode h fun b a hb => ?_
  rw [zeroRaw, ← decodeNat_of_decode hb, Bool.eq_iff_iff]
  simp [decodeNat_eq_zero_iff]

private theorem raw_of_zeros {u : List Bool} {l : List ℕ} (h : bitDecode u = some l)
    (hz : ∀ e ∈ l, e = 0) : u = List.replicate l.length false := by
  obtain ⟨bs, -, rfl, hf⟩ := blocks_of_decode h
  clear h
  revert hz
  induction hf with
  | nil => intro _; rfl
  | cons hba _ ih =>
    intro hz
    have hb := (decodeNat_eq_zero_iff _).mp ((decodeNat_of_decode hba).trans (hz _ (by simp)))
    subst hb
    rw [List.map_cons, List.flatten_cons, ih fun e he => hz e (List.mem_cons_of_mem _ he)]
    rfl

private theorem countCheck_eq {x : List Bool} {bs : List (List Bool)}
    (h : undelimitBlocks x = some bs) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false x [false, false] =
      decide bs.Nodup := by
  simp only [Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck, h]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  constructor
  · intro hc a
    by_cases ha : a ∈ bs
    · have := hc a ha
      simp at this
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro hc a _
    have := hc a
    simp
    omega

private theorem blocks_row {r : List Bool} {row : List (List ℕ)} (h : bitDecode r = some row)
    (hz : ∀ t ∈ row, ∀ e ∈ t, e = 0) :
    undelimitBlocks r = some ((row.map List.length).map fun a => List.replicate a false) ∧
      r = ((((row.map List.length).map fun a => List.replicate a false)).map delimit).flatten := by
  obtain ⟨bs, hb, hr, hf⟩ := blocks_of_decode h
  have hbs : bs = (row.map List.length).map fun a => List.replicate a false := by
    clear h hb hr
    revert hz
    induction hf with
    | nil => intro _; rfl
    | cons hba _ ih =>
      intro hz
      rw [List.map_cons, List.map_cons, raw_of_zeros hba (hz _ (by simp)),
        ih fun t ht => hz t (List.mem_cons_of_mem _ ht)]
  subst hbs
  exact ⟨hb, hr⟩

/-- The raw form of a unary row with the given entry lengths. -/
private def enc2 (L : List ℕ) : List Bool :=
  ((L.map fun a => List.replicate a false).map delimit).flatten

private theorem enc2_injective : Function.Injective enc2 := by
  intro L L' h
  have := congrArg undelimitBlocks h
  simp only [enc2, undelimitBlocks_flatten_delimit, Option.some.injEq] at this
  exact List.map_injective_iff.mpr (List.replicate_left_injective false) this

private theorem unframe_frames (qs : List (List Bool)) :
    unframeBits ((qs.map delimit).flatten) = qs.flatten := by
  induction qs with
  | nil => simp [unframeBits]
  | cons q qs ih =>
    unfold unframeBits at ih ⊢
    rw [List.map_cons, List.flatten_cons, blocks_frame, ih]
    simp

private theorem flatten_replicate_false (N : ℕ) :
    (List.replicate N [false]).flatten = List.replicate N false := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons, ih]
    rfl

private theorem undelimitBlocks_replicate (N : ℕ) :
    undelimitBlocks (List.replicate N false) = some (List.replicate N []) := by
  have h : List.replicate N false = ((List.replicate N ([] : List Bool)).map delimit).flatten := by
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [List.replicate_succ, List.replicate_succ, List.map_cons, List.flatten_cons, ← ih]
      rfl
  rw [h, undelimitBlocks_flatten_delimit]

private theorem marks_list {Pr : List Bool} {P : List ℕ} (h : bitDecode Pr = some P) :
    marks [false] Pr = List.replicate P.length false := by
  obtain ⟨bs, -, rfl, hf⟩ := blocks_of_decode h
  rw [Cslib.Complexity.PolynomialEncoding.StreamScan.marks_frames, hf.length_eq,
    flatten_replicate_false]

private theorem unframe_zeros {Sr : List Bool} {S : List (List ℕ)} (h : bitDecode Sr = some S)
    (hz : ∀ s ∈ S, ∀ e ∈ s, e = 0) :
    unframeBits Sr = List.replicate (S.map List.length).sum false := by
  obtain ⟨bs, -, rfl, hf⟩ := blocks_of_decode h
  rw [unframe_frames]
  clear h
  revert hz
  induction hf with
  | nil => intro _; rfl
  | cons hba _ ih =>
    intro hz
    rw [List.flatten_cons, raw_of_zeros hba (hz _ (by simp)),
      ih fun s hs => hz s (List.mem_cons_of_mem _ hs)]
    simp

private theorem frameAt_getD {x : List Bool} {S : List (List ℕ)}
    (h : bitDecode x = some S) (j : List Bool) :
    bitDecode (α := List ℕ) (frameAt j x) = some (S.getD (decodeNat j) []) := by
  by_cases hj : decodeNat j < S.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode h hj
  · obtain ⟨bs, hb, -, hf⟩ := blocks_of_decode h
    have hl := hf.length_eq
    simp only [frameAt, hb]
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem and_congr_of {a b c d : Bool} (hab : a = b) (h : b = true → c = d) :
    (a && c) = (b && d) := by
  subst hab
  cases a
  · rfl
  · simp [h rfl]

private theorem pos_raw (r : List Bool) : (!r.isEmpty) = decide (0 < decodeNat r) := by
  cases r with
  | nil => rfl
  | cons x l =>
    have : decodeNat (x :: l) ≠ 0 := fun h0 => by simpa using (decodeNat_eq_zero_iff _).mp h0
    simp [Nat.pos_of_ne_zero this]

private theorem anyPair_eq {Ar : List Bool} {A : List (ℕ × ℕ)} (hA : bitDecode Ar = some A)
    (u v : List Bool) :
    anyF pairEqRaw (delimit u ++ v) Ar =
      A.any fun c => decide (c.1 = decodeNat u) && decide (c.2 = decodeNat v) := by
  refine anyF_decode hA fun r c hr => ?_
  obtain ⟨h1, h2⟩ := pair_nat hr
  simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, h1, h2]

private theorem wf_eq {Pr Br Ar Kr : List Bool} {P : List ℕ} {b K : ℕ} {A : List (ℕ × ℕ)}
    (hP : bitDecode Pr = some P) (hB : decodeNat Br = b) (hA : bitDecode Ar = some A)
    (hK : decodeNat Kr = K) : wfRaw Pr Br Ar Kr = wfOk P b A K := by
  have e1 : allF oneRaw [] Pr = P.all fun l => decide (l = 1) :=
    allF_decode hP fun e v he => by
      simp only [oneRaw, decodeNat_of_decode he]
      rfl
  have e2 : allF arcOkRaw Pr Ar = A.all (arcOk P.length) :=
    allF_decode hA fun p a hp => by
      obtain ⟨h1, h2⟩ := pair_nat hp
      simp only [arcOkRaw, arcOk, frameLt_decode hP, h1, h2]
  have e3 : allF transRowRaw Ar Ar = A.all fun a => A.all (transOk A a) :=
    allF_decode hA fun p a hp => allF_decode hA fun q a' hq => by
      obtain ⟨h1, h2⟩ := pair_nat hp
      obtain ⟨h3, h4⟩ := pair_nat hq
      simp only [transStepRaw, transOk, firstFrame_delimit, afterFrame_delimit, anyPair_eq hA,
        h1, h2, h3, h4]
  unfold wfRaw wfOk
  rw [e1, e2, e3, pos_raw, pos_raw, hB, hK]

private theorem two_eq : decodeNat [false, true] = 2 := rfl

private theorem row_eq {Br s r : List Bool} {sl : List ℕ} {rl : List (List ℕ)}
    (hs : bitDecode s = some sl) (hr : bitDecode r = some rl) :
    rowOkRaw Br s r = rowOk (decodeNat Br) sl rl := by
  simp only [rowOkRaw, rowOk, zerosRaw_eq hs, frameCountEq_decode hr, two_eq]
  refine and_congr_of rfl fun hz => and_congr_of rfl fun hl => ?_
  have hall : allF zrowRaw [] r = rl.all zeros :=
    allF_decode hr fun t tl ht => zerosRaw_eq ht
  rw [hall]
  refine and_congr_of rfl fun ha => ?_
  have hsr := raw_of_zeros hs (by simpa [zeros] using hz)
  have hzr : ∀ t ∈ rl, ∀ e ∈ t, e = 0 := fun t ht => by
    simpa [zeros] using List.all_eq_true.mp ha t ht
  have hre := (blocks_row hr hzr).2
  simp only [decide_eq_true_eq] at hl
  match rl, hl, hre with
  | [t₀, t₁], _, hre =>
    have e : r = delimit (List.replicate t₀.length false) ++
        (delimit (List.replicate t₁.length false) ++ []) := by
      rw [hre]
      rfl
    rw [e, firstFrame_delimit, afterFrame_delimit, firstFrame_delimit, hsr, unary_eq,
      ← List.replicate_succ']
    simp only [frameLt, undelimitBlocks_replicate, List.length_replicate, List.headD_cons,
      List.tail_cons]
    by_cases hb : t₁.length < decodeNat Br
    · have hb' : ¬ decodeNat Br < t₁.length + 1 := by omega
      simp only [hb, hb', decide_true, decide_false, Bool.not_false, Bool.and_true]
      rfl
    · have hb' : decodeNat Br < t₁.length + 1 := by omega
      simp [hb, hb']

private theorem count_eq {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {Pr Sr : List Bool} {P : List α} {S : List β} (hP : bitDecode Pr = some P)
    (hS : bitDecode Sr = some S) :
    all2 trueRaw [] Pr Sr = decide (P.length = S.length) := by
  rw [all2_decode (Q := fun (_ : α) (_ : β) => true) hP hS fun _ _ _ _ _ _ => rfl]
  simp

private theorem rows_eq {Br Sr Rr : List Bool} {S : List (List ℕ)} {R : List (List (List ℕ))}
    (hS : bitDecode Sr = some S) (hR : bitDecode Rr = some R) :
    all2 rowOkRaw Br Sr Rr =
      (decide (S.length = R.length) && (S.zip R).all fun p => rowOk (decodeNat Br) p.1 p.2) :=
  all2_decode hS hR fun _ _ _ _ hs hr => row_eq hs hr

private theorem distinct_eq {Rr : List Bool} {R : List (List (List ℕ))}
    (hR : bitDecode Rr = some R) (hz : ∀ r ∈ R, ∀ t ∈ r, ∀ e ∈ t, e = 0) :
    Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false Rr [false, false] =
      decide (R.map (List.map List.length)).Nodup := by
  obtain ⟨bs, hb, -, hf⟩ := blocks_of_decode hR
  have hbs : bs = (R.map (List.map List.length)).map enc2 := by
    clear hb hR
    revert hz
    induction hf with
    | nil => intro _; rfl
    | cons hba _ ih =>
      intro hz
      rw [List.map_cons, List.map_cons, ← ih fun r hr => hz r (List.mem_cons_of_mem _ hr),
        (blocks_row hba (hz _ (by simp))).2]
      rfl
  rw [countCheck_eq hb, hbs]
  simp only [List.nodup_map_iff enc2_injective]

private theorem precs_eq {Sr Ar : List Bool} {S : List (List ℕ)} {A : List (ℕ × ℕ)}
    (hS : bitDecode Sr = some S) (hA : bitDecode Ar = some A) (hz : ∀ s ∈ S, ∀ e ∈ s, e = 0) :
    allF precRaw Sr Ar = A.all (precOk S) := by
  have hz' : ∀ j, ∀ e ∈ S.getD j [], e = 0 := by
    intro j e he
    rcases lt_or_ge j S.length with hj | hj
    · exact hz _ (getD_mem [] hj) e he
    · rw [List.getD_eq_default _ _ hj] at he
      simp at he
  refine allF_decode hA fun p a hp => ?_
  obtain ⟨h₁, h₂⟩ := pair_nat hp
  unfold precRaw precOk
  rw [raw_of_zeros (frameAt_getD hS (firstFrame p)) (hz' _),
    raw_of_zeros (frameAt_getD hS (afterFrame p)) (hz' _), unary_lt, h₁, h₂]

private theorem sum_eq {Kr Sr Pr : List Bool} {K : ℕ} {S : List (List ℕ)} {P : List ℕ}
    (hK : decodeNat Kr = K) (hS : bitDecode Sr = some S) (hP : bitDecode Pr = some P)
    (hz : ∀ s ∈ S, ∀ e ∈ s, e = 0) :
    (!frameLt Kr (unframeBits Sr ++ marks [false] Pr)) =
      decide ((S.map List.length).sum + P.length ≤ K) := by
  rw [unframe_zeros hS hz, marks_list hP, List.replicate_append_replicate]
  simp only [frameLt, undelimitBlocks_replicate, List.length_replicate, hK]
  rw [Bool.eq_iff_iff]
  simp

private theorem zeros_of {b : ℕ} {S : List (List ℕ)} {R : List (List (List ℕ))}
    (hSR : S.length = R.length) (hrows : ∀ p ∈ S.zip R, rowOk b p.1 p.2 = true) :
    (∀ s ∈ S, ∀ e ∈ s, e = 0) ∧ ∀ r ∈ R, ∀ t ∈ r, ∀ e ∈ t, e = 0 := by
  constructor
  · intro s hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
    have := row_of hSR hrows (j := j) (by omega)
    rw [List.getD_eq_getElem _ _ hj] at this
    exact (rowOk_iff.mp this).1
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have := row_of hSR hrows hj
    rw [List.getD_eq_getElem _ _ hj] at this
    exact (rowOk_iff.mp this).2.2.1

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {P : List ℕ} {b : ℕ} {A : List (ℕ × ℕ)} {K : ℕ}
    {S : List (List ℕ)} {R : List (List (List ℕ))}
    (hx : bitDecode x = some (P, b, A, K)) (hw : bitDecode w = some (S, R)) :
    checkRaw x w = check P b A K S R := by
  obtain ⟨hP, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hB, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hA, hK⟩ := decode_pair_fields hx₂
  obtain ⟨hS, hR⟩ := decode_pair_fields hw
  have eb := decodeNat_of_decode hB
  have ek := decodeNat_of_decode hK
  unfold checkRaw check
  refine and_congr_of (wf_eq hP eb hA ek) fun _ => and_congr_of ?_ fun h => ?_
  · rw [count_eq hP hS, rows_eq hS hR, eb]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨-, hSR, hrows⟩ := h
    obtain ⟨hzS, hzR⟩ := zeros_of hSR hrows
    rw [distinct_eq hR hzR, precs_eq hS hA hzS, sum_eq ek hS hP hzS]

private theorem verify_of_decode {x w : List Bool} {P : List ℕ} {b : ℕ} {A : List (ℕ × ℕ)}
    {K : ℕ} {S : List (List ℕ)} {R : List (List (List ℕ))}
    (hx : bitDecode x = some (P, b, A, K)) (hw : bitDecode w = some (S, R)) :
    verify (x, w) = check P b A K S R := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := PrecedenceConstrainedSchedulingInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCount {f g : List Bool → List Bool} (hf : IsPolyTime f)
    (hg : IsPolyTime g) :
    IsPolyTime fun s =>
      Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck false (f s) (g s) :=
  (polyPair hf hg).comp
    (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE : IsPolyTime (fun _ : List Bool => ([] : List Bool)) := polyConst []
  have hZero : IsPolyTime fun s => zeroRaw (firstFrame s) (afterFrame s) := hA.comp polyIsEmpty
  have hZrow : IsPolyTime fun s => zrowRaw (firstFrame s) (afterFrame s) := polyAllF hZero hE hA
  have hOne : IsPolyTime fun s => oneRaw (firstFrame s) (afterFrame s) :=
    polyNatEq hA (polyConst [true])
  have hArc : IsPolyTime fun s => arcOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyFrameLt (hA.comp hF) hF) (polyFrameLt (hA.comp hA) hF)
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hTrans : IsPolyTime fun s => transStepRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNotB (polyNatEq ((hF.comp hA).comp hA) (hA.comp hF)))
      (polyAnyF hPair (polyPack ((hF.comp hA).comp hF) (hA.comp hA)) (hF.comp hF))
  have hTransRow : IsPolyTime fun s => transRowRaw (firstFrame s) (afterFrame s) :=
    polyAllF hTrans (polyPack hF hA) hF
  have hRow : IsPolyTime fun s => rowOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyAllF hZero hE (hA.comp hF))
      (combine Bool.and (polyFrameCountEq (polyConst [false, true]) (hA.comp hA))
        (combine Bool.and (polyAllF hZrow hE (hA.comp hA))
          (combine Bool.and (polyNatEq ((hA.comp hA).comp hF) (hA.comp hF))
            (polyNotB (polyFrameLt hF
              (polyAppend (((hA.comp hA).comp hA).comp hF) (polyConst [false])))))))
  have hPrec : IsPolyTime fun s => precRaw (firstFrame s) (afterFrame s) :=
    polyNatLt (polyFrameAt (hA.comp hF) hF) (polyFrameAt (hA.comp hA) hF)
  have hTrue : IsPolyTime fun s => trueRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := hE.comp polyIsEmpty
  have hOnes : IsPolyTime (marks [false]) := polyBlocks _ _ _
  have hUnf : IsPolyTime unframeBits := polyBlocks _ _ _
  have hP := hX.comp hF
  have hB := (hX.comp hA).comp hF
  have hAr := ((hX.comp hA).comp hA).comp hF
  have hK := ((hX.comp hA).comp hA).comp hA
  have hS := hW.comp hF
  have hR := hW.comp hA
  have c1 : IsPolyTime fun s => wfRaw (firstFrame (X s)) (firstFrame (afterFrame (X s)))
      (firstFrame (afterFrame (afterFrame (X s)))) (afterFrame (afterFrame (afterFrame (X s)))) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyAllF hOne hE hP) (polyNotB (hB.comp polyIsEmpty))) (polyAllF hArc hP hAr))
      (polyAllF hTransRow hAr hAr)) (polyNotB (hK.comp polyIsEmpty))
  have c2 := polyAll2 hTrue hE hP hS
  have c3 := polyAll2 hRow hB hS hR
  have c4 := polyCount hR (polyConst [false, false])
  have c5 := polyAllF hPrec hS hAr
  have c6 := polyNotB (polyFrameLt hK (polyAppend (hS.comp hUnf) (hP.comp hOnes)))
  exact combine Bool.and c1
    (combine Bool.and (combine Bool.and c2 c3) (combine Bool.and (combine Bool.and c4 c5) c6))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable PrecedenceConstrainedSchedulingInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod (polyDecodable_list (polyDecodable_prod
        polyDecodable_nat polyDecodable_nat)) polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_list (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (bitEncode a).length ≤ B) : (bitEncode l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    change (delimit (bitEncode a) ++ bitEncode l).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons]
    nlinarith

private theorem length_encode_unary (v : ℕ) :
    (bitEncode (List.replicate v (0 : ℕ))).length ≤ v := by
  have := length_encode_list_le (List.replicate v (0 : ℕ)) 0 fun a ha => by
    rw [List.eq_of_mem_replicate ha]
    exact le_rfl
  simpa using this

/-- **The certificate is short.** The certificate of a compressed schedule is at most
`16 (|x| + 1)²` bits long on an encoding `x`. -/
private theorem length_cert_le {x : List Bool} {P : List ℕ} {b : ℕ} {A : List (ℕ × ℕ)} {K : ℕ}
    (hx : bitDecode x = some (P, b, A, K)) {τ : Fin P.length → ℕ} (hlt : ∀ t, τ t < P.length) :
    (bitEncode ((certS τ, certR τ) : Certificate)).length ≤ 16 * (x.length + 1) ^ 2 := by
  have hn : P.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
  have hslot : ∀ t, slot τ t < P.length := fun t =>
    (slot_lt τ t).trans_le ((Finset.card_filter_le _ _).trans (by simp))
  have hS : (bitEncode (certS τ)).length ≤ P.length * (2 * P.length + 1) := by
    have := length_encode_list_le (certS τ) P.length fun a ha => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact (length_encode_unary _).trans (hlt j).le
    simpa [certS] using this
  have hR : (bitEncode (certR τ)).length ≤ P.length * (2 * (2 * (2 * P.length + 1)) + 1) := by
    have := length_encode_list_le (certR τ) (2 * (2 * P.length + 1)) fun a ha => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      have := length_encode_list_le [List.replicate (τ j) 0, List.replicate (slot τ j) 0]
        P.length fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact (length_encode_unary _).trans (hlt j).le
          · exact (length_encode_unary _).trans (hslot j).le
      simpa using this
    simpa [certR] using this
  change (delimit (bitEncode (certS τ)) ++ bitEncode (certR τ)).length ≤ _
  simp only [List.length_append, length_delimit]
  have h₁ : P.length * P.length ≤ x.length * x.length := Nat.mul_le_mul hn hn
  nlinarith

end Helpers

/-- **PRECEDENCE CONSTRAINED SCHEDULING with total completion time (`P|prec;p_i=1|ΣC_i`) belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceConstrainedSchedulingTotalCompletion_mem_NP :
    precedenceConstrainedSchedulingTotalCompletionDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PrecedenceConstrainedSchedulingInstance) x with
  | none =>
    simp [precedenceConstrainedSchedulingTotalCompletionDec, hx, verify_of_decode_none_left hx]
  | some i =>
    obtain ⟨P, b, A, K⟩ := i
    simp only [precedenceConstrainedSchedulingTotalCompletionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hcap, hprec, hK⟩
      obtain ⟨τ, hτcap, hτprec, hτK, hτlt⟩ := compress hw hcap hprec hK
      refine ⟨MetaMathlibExt.BitstringEncoding.bitEncode ((certS τ, certR τ) : Certificate),
        ?_, ?_⟩
      · simpa using length_cert_le hx hτlt
      · rw [verify_of_decode hx (MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode _)]
        exact check_complete hw hτcap hτprec hτK
    · rintro ⟨w, -, hv⟩
      cases hw : MetaMathlibExt.BitstringEncoding.bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some T =>
        obtain ⟨S, R⟩ := T
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletion
