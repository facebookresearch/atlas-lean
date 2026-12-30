/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Weighted completion on two multipurpose machines with unit jobs in chains

The certificate has one row per job, in job order: a chain label, a machine and a start time. The
verifier checks the machine sets, the unit times, the arcs, that jobs starting together use
different machines, and the total weighted completion time.

To certify that the arcs form chains, the verifier checks that every arc joins jobs with equal
labels and increasing start times, that jobs with equal labels do not start together, and that of
two jobs with equal labels the later one ends an arc from a job starting no earlier than the other.
Two jobs with equal labels are then joined by a path, so no job has two immediate predecessors or
two immediate successors. For a yes-instance, the certificate that `complete` builds labels each job
by a representative of its component of the precedence graph, and ranks the occupied times, so that
every start time is smaller than the number of jobs. This works for zero weights too: the small
start times come from the ranking, not from dividing the bound by a weight.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MultiPurposeJobShopThreeJobs (Operation opLength)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultipurposeParallelTwoMachinesUnitChainsMakespan
  (MultipurposeParallelTwoMachinesUnitChainsMakespanInstance IsChains)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Relation (TransGen ReflTransGen)

private abbrev Input := MPMParallelTwoMachinesUnitChainsWeightedCompletionInstance
private abbrev Job := List (ℕ × List ℕ)
-- The chain label, the machine and the start time of a job.
private abbrev Row := ℕ × ℕ × ℕ
private abbrev count (i : Input) := i.1.1.2.1.length
private abbrev BaseOK (i : Input) :=
  MultipurposeParallelTwoMachinesUnitChainsMakespan.WellFormed i.1
private abbrev entry (s : List Row) (j : ℕ) : Row := s.getD j (0, 0, 0)
private abbrev price (i : Input) (u : ℕ → ℕ) (j : ℕ) := i.2.getD j 0 * (u j + 1)

-- The job is one unit operation, its machines are among `1` and `2`, and its row uses one of them.
private def fits (job : Job) (r : Row) : Bool :=
  decide (job.length = 1) && job.all fun o => decide (o.1 = 1) &&
    o.2.all (fun m => decide (m = 1) || decide (m = 2)) && decide (r.2.1 ∈ o.2)

-- The arc `e` joins two of the `n` jobs, with equal labels and increasing start times.
private def forward (n : ℕ) (s : List Row) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && decide ((entry s e.1).1 = (entry s e.2).1) &&
    decide ((entry s e.1).2.2 < (entry s e.2).2.2)

-- If the jobs `j ≠ k` start together, then they have different machines and labels. If `k` starts
-- after `j` and has the same label, then it ends an arc from a job starting no earlier than `j`.
private def apart (E : List (ℕ × ℕ)) (s : List Row) (j k : ℕ) : Bool :=
  (decide (j = k) || !decide ((entry s j).2.2 = (entry s k).2.2) ||
    (!decide ((entry s j).2.1 = (entry s k).2.1) && !decide ((entry s j).1 = (entry s k).1))) &&
  (!decide ((entry s j).1 = (entry s k).1) || !decide ((entry s j).2.2 < (entry s k).2.2) ||
    E.any fun e => decide (e.2 = k) && !decide ((entry s e.1).2.2 < (entry s j).2.2))

-- The verifier. Rows past the last job are ignored.
private def check (i : Input) (s : List Row) : Bool :=
  decide (i.1.1.1 = 2) && decide (i.2.length = count i) && i.1.2.all (forward (count i) s) &&
  ((List.range (count i)).all fun j => fits (i.1.1.2.1.getD j []) (entry s j) &&
    (List.range (count i)).all (apart i.1.2 s j)) &&
  !decide (i.1.1.2.2 < ((List.range (count i)).map (price i fun j => (entry s j).2.2)).sum)

attribute [local fun_prop] PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw fun z : Input × List Row => check z.1 z.2 := by
  unfold check forward fits apart entry price
  fun_prop

/-! ### Labels certify chains -/

-- Suppose that every arc joins jobs with equal labels `c` and increasing times `t`; that if jobs
-- `j` and `k` have equal labels and `t j < t k`, then some arc ends at `k` and starts at a job `l`
-- with `t j ≤ t l`; and that jobs with equal labels and equal times are equal. Then the arcs are
-- acyclic and form chains.
private theorem chains_of_labels {i : MultipurposeParallelTwoMachinesUnitChainsMakespanInstance}
    {c t : Fin i.1.2.1.length → ℕ} (arc : ∀ j k, Prec i.2 j k → c j = c k ∧ t j < t k)
    (link : ∀ j k, c j = c k → t j < t k → ∃ l, Prec i.2 l k ∧ t j ≤ t l)
    (inj : ∀ j k, t j = t k → c j = c k → j = k) :
    (∀ j : Fin i.1.2.1.length, ¬TransGen (Prec i.2) j j) ∧ IsChains i := by
  have mono (j k) (h : TransGen (Prec i.2) j k) : c j = c k ∧ t j < t k := by
    induction h with
    | single h => exact arc _ _ h
    | tail _ h ih => exact ⟨ih.1.trans (arc _ _ h).1, ih.2.trans (arc _ _ h).2⟩
  have path (j k) (hc : c j = c k) (ht : t j < t k) : TransGen (Prec i.2) j k := by
    induction hm : t k using Nat.strong_induction_on generalizing k with
    | _ m ih =>
      obtain ⟨l, hl, le⟩ := link j k hc ht
      obtain ⟨hcl, hlt⟩ := arc l k hl
      rcases le.eq_or_lt with eq | lt
      · exact .single (inj j l eq (hc.trans hcl.symm) ▸ hl)
      · exact .tail (ih _ (hm ▸ hlt) l (hc.trans hcl.symm) lt rfl) hl
  have comparable (j k) (hc : c j = c k) :
      j = k ∨ TransGen (Prec i.2) j k ∨ TransGen (Prec i.2) k j := by
    rcases lt_trichotomy (t j) (t k) with h | h | h
    · exact .inr (.inl (path j k hc h))
    · exact .inl (inj j k h hc)
    · exact .inr (.inr (path k j hc.symm h))
  refine ⟨fun j h => lt_irrefl _ (mono j j h).2, fun j a b ha hb => ?_, fun j a b ha hb => ?_⟩
  · rcases comparable a b ((mono _ _ ha.1).1.symm.trans (mono _ _ hb.1).1) with h | h | h
    · exact h
    · exact (hb.2 a ⟨ha.1, h⟩).elim
    · exact (ha.2 b ⟨hb.1, h⟩).elim
  · rcases comparable a b ((mono _ _ ha.1).1.trans (mono _ _ hb.1).1.symm) with h | h | h
    · exact h
    · exact (ha.2 b ⟨h, hb.1⟩).elim
    · exact (hb.2 a ⟨h, ha.1⟩).elim

-- Conversely, if the arcs form chains and increase the times `t`, then some labels below the
-- number of jobs satisfy, together with `t`, the three hypotheses of `chains_of_labels`.
private theorem labels_of_chains {i : MultipurposeParallelTwoMachinesUnitChainsMakespanInstance}
    (hc : IsChains i) {t : Fin i.1.2.1.length → ℕ} (inc : ∀ j k, Prec i.2 j k → t j < t k) :
    ∃ c : Fin i.1.2.1.length → ℕ, (∀ j, c j < i.1.2.1.length) ∧
      (∀ j k, Prec i.2 j k → c j = c k) ∧
      (∀ j k, c j = c k → t j < t k → ∃ l, Prec i.2 l k ∧ t j ≤ t l) ∧
      ∀ j k, t j = t k → c j = c k → j = k := by
  have mono (j k) (h : TransGen (Prec i.2) j k) : t j < t k := by
    induction h with
    | single h => exact inc _ _ h
    | tail _ h ih => exact ih.trans (inc _ _ h)
  -- Every path refines to a path of immediate predecessors.
  have cover (j k : Fin i.1.2.1.length) (h : TransGen (Prec i.2) j k) :
      TransGen (ImmediatePredecessor i.2) j k := by
    induction hd : t k - t j using Nat.strong_induction_on generalizing j k with
    | _ d ih =>
      by_cases hn : ∃ l, TransGen (Prec i.2) j l ∧ TransGen (Prec i.2) l k
      · obtain ⟨l, hj, hk⟩ := hn
        have := mono _ _ hj
        have := mono _ _ hk
        exact (ih _ (by omega) _ _ hj rfl).trans (ih _ (by omega) _ _ hk rfl)
      · exact .single ⟨h, not_exists.mp hn⟩
  have comparable (j k : Fin i.1.2.1.length) (h : Relation.EqvGen (Prec i.2) j k) :
      ReflTransGen (ImmediatePredecessor i.2) j k ∨
        ReflTransGen (ImmediatePredecessor i.2) k j := by
    induction h with
    | rel _ _ h => exact .inl (cover _ _ (.single h)).to_reflTransGen
    | refl => exact .inl .refl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ =>
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact .inl (h₁.trans h₂)
      · rw [← Relation.reflTransGen_swap] at h₁ h₂
        exact (h₁.total_of_right_unique (by exact fun _ _ _ => hc.2 _ _ _) h₂).symm.imp
          Relation.reflTransGen_swap.mp Relation.reflTransGen_swap.mp
      · exact h₁.total_of_right_unique (fun _ _ _ => hc.1 _ _ _) h₂
      · exact .inr (h₂.trans h₁)
  have path (j k) (h : ReflTransGen (ImmediatePredecessor i.2) j k) :
      j = k ∨ t j < t k ∧ ∃ l, Prec i.2 l k ∧ t j ≤ t l := by
    refine (Relation.reflTransGen_iff_eq_or_transGen.mp h).imp Eq.symm fun h => ?_
    replace h : TransGen (Prec i.2) j k := Relation.TransGen.lift' id (fun _ _ h => h.1) _ _ h
    refine ⟨mono _ _ h, ?_⟩
    cases h with
    | single h => exact ⟨_, h, le_rfl⟩
    | tail h' h => exact ⟨_, h, (mono _ _ h').le⟩
  have key (j k : Fin i.1.2.1.length)
      (h : (Quot.mk (Prec i.2) j).out.val = (Quot.mk (Prec i.2) k).out.val) :=
    comparable j k (Quot.eqvGen_exact (by
      rw [← Quot.out_eq (Quot.mk _ j), Fin.ext h, Quot.out_eq]))
  refine ⟨fun j => (Quot.mk (Prec i.2) j).out.val, fun j => Fin.isLt _,
    fun j k h => congrArg (·.out.val) (Quot.sound h), fun j k h ht => ?_, fun j k ht h => ?_⟩
  all_goals rcases key j k h with h | h <;> rcases path _ _ h with h | ⟨h, l⟩
  · exact (ht.ne (congrArg t h)).elim
  · exact l
  · exact (ht.ne' (congrArg t h)).elim
  · exact (h.not_gt ht).elim
  · exact h
  · exact (h.ne ht).elim
  · exact h.symm
  · exact (h.ne' ht).elim

/-! ### Soundness and completeness -/

private def operationEquiv {i : Input} (h : BaseOK i) : Fin (count i) ≃ Operation i.1.1 where
  toFun j := ⟨j, ⟨0, by rw [(h.2.1 _ (List.get_mem _ j)).1]; decide⟩⟩
  invFun := Sigma.fst
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j, k⟩
    have he : k.val = 0 := by have := (h.2.1 _ (List.get_mem _ j)).1; omega
    exact congrArg (Sigma.mk j) (Fin.ext he.symm)

private theorem unitTime {i : Input} (h : BaseOK i) (t : Operation i.1.1) :
    opLength i.1.1 t = 1 := (h.2.1 _ (List.get_mem _ t.1)).2 _ (List.get_mem _ t.2)

private theorem total {i : Input} (h : BaseOK i) (u : ℕ → ℕ) :
    (∑ t : Operation i.1.1, weight i t.1 * (u t.1.val + opLength i.1.1 t)) =
      ∑ j ∈ Finset.range (count i), price i u j := by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  apply Fintype.sum_equiv (operationEquiv h)
  intro j
  rw [unitTime h]
  rfl

-- An instance with an accepted certificate is well formed and feasible.
private theorem sound {i : Input} {s : List Row} (h : check i s = true) :
    WellFormed i ∧ MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible i := by
  simp only [check, forward, fits, apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt] at h
  obtain ⟨⟨⟨⟨hm, hl⟩, arcs⟩, rows⟩, cost⟩ := h
  have each (j : Fin (count i)) := (rows j j.isLt).1
  simp only [List.getD_eq_getElem _ _ (Fin.isLt _), ← List.get_eq_getElem] at each
  obtain ⟨acyclic, chains⟩ := chains_of_labels (i := i.1) (c := fun j => (entry s j).1)
    (t := fun j => (entry s j).2.2) (fun j k h => ⟨(arcs _ h).1.2, (arcs _ h).2⟩)
    (fun j k hc ht => by
      obtain (h | h) | ⟨e, he, hk, le⟩ := ((rows j j.isLt).2 k k.isLt).2
      · exact (h hc).elim
      · exact (h.not_gt ht).elim
      · exact ⟨⟨e.1, (arcs e he).1.1.1⟩, show (e.1, k.val) ∈ i.1.2 from hk ▸ he, le⟩)
    fun j k ht hc => by
      obtain (h | h) | h := ((rows j j.isLt).2 k k.isLt).1
      · exact Fin.ext h
      · exact (h ht).elim
      · exact (h.2 hc).elim
  have hw : BaseOK i := by
    refine ⟨⟨hm, ?_, ?_, ?_⟩, ?_, ⟨fun e he => (arcs e he).1.1, acyclic⟩, chains⟩ <;>
      rw [List.forall_mem_iff_get]
    · exact fun j => List.ne_nil_of_length_pos (by rw [(each j).1]; decide)
    · exact fun j o ho => List.ne_nil_of_mem ((each j).2 o ho).2
    · intro j o ho m hmo
      have := ((each j).2 o ho).1.2 m hmo
      omega
    · exact fun j => ⟨(each j).1, fun o ho => ((each j).2 o ho).1.1⟩
  refine ⟨⟨hw, hl⟩, fun t => (entry s t.1).2.1, fun t => (entry s t.1).2.2,
    ⟨fun t => ((each t.1).2 _ (List.get_mem _ t.2)).2, ?_, ?_⟩, ?_,
    (total hw fun j => (entry s j).2.2).le.trans cost⟩
  · intro t t' hn ha _ _
    rw [unitTime hw, unitTime hw]
    obtain (h | h) | h := ((rows t.1 t.1.isLt).2 t'.1 t'.1.isLt).1
    · exact (hn ((operationEquiv hw).symm.injective (Fin.ext h))).elim
    · exact lt_or_gt_of_ne h
    · exact (h.1 ha).elim
  · intro j k l hk
    have := (each j).1
    omega
  · intro t t' hp
    rw [unitTime hw]
    exact (arcs _ hp).2

-- Rank the occupied times. A strict inequality between two of them remains strict.
private theorem ranks {n : ℕ} (t : Fin n → ℕ) :
    ∃ b : Fin n → ℕ, (∀ j, b j < n ∧ b j ≤ t j) ∧ ∀ j k, t j < t k → b j < b k := by
  let times := Finset.univ.image t
  let earlier := fun j => times.filter (· < t j)
  have mem (j) : t j ∈ times := Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine ⟨fun j => (earlier j).card, fun j => ⟨?_, ?_⟩, fun j k hjk => ?_⟩
  · have h : earlier j ⊂ times := Finset.filter_ssubset.mpr ⟨_, mem j, lt_irrefl _⟩
    exact (Finset.card_lt_card h).trans_le (Finset.card_image_le.trans (by simp))
  · rw [← Finset.card_range (t j)]
    exact Finset.card_le_card fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  · apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun sub => ?_⟩
    · obtain ⟨hx, lt⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, lt.trans hjk⟩
    · exact lt_irrefl _ (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨mem j, hjk⟩))).2

-- A well-formed feasible instance has an accepted certificate with one row per job, whose labels
-- and start times are below the number of jobs and whose machines are at most `2`.
private theorem complete {i : Input} (hw : WellFormed i)
    (hf : MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible i) :
    ∃ s, check i s = true ∧ s.length = count i ∧
      ∀ r ∈ s, r.1 < count i ∧ r.2.1 ≤ 2 ∧ r.2.2 < count i := by
  obtain ⟨a, t, hs, hp, hc⟩ := hf
  let e := operationEquiv hw.1
  obtain ⟨b, hb, mono⟩ := ranks (fun j => t (e j))
  have inc (p q : Operation i.1.1) (h : t p + opLength i.1.1 p ≤ t q) : b p.1 < b q.1 := by
    rw [unitTime hw.1] at h
    apply mono
    change t (e (e.symm p)) < t (e (e.symm q))
    simpa only [Equiv.apply_symm_apply] using (show t p < t q from h)
  have arc (j k) (h : Prec i.1.2 j k) : b j < b k := inc (e j) (e k) (hp (e j) (e k) h)
  obtain ⟨c, hcn, hca, link, inj⟩ := labels_of_chains hw.1.2.2.2 arc
  let s := List.ofFn fun j => (c j, a (e j), b j)
  have len : s.length = count i := List.length_ofFn
  have atRow (j : Fin (count i)) : entry s j.val = (c j, a (e j), b j) := by
    rw [entry, List.getD_eq_getElem _ _ (len.symm ▸ j.isLt)]
    exact List.getElem_ofFn _
  have two {j o m} (ho : o ∈ i.1.1.2.1.get j) (h : m ∈ o.2) : m = 1 ∨ m = 2 := by
    have := hw.1.1.2.2.2 _ (List.get_mem _ j) o ho m h
    rw [hw.1.1.1] at this
    omega
  refine ⟨s, ?_, len, fun r hr => ?_⟩
  · simp only [check, forward, fits, apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.any_eq_true, List.mem_range, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    refine ⟨⟨⟨⟨hw.1.1.1, hw.2⟩, fun p h => ?_⟩, fun j hj => ⟨?_, fun k hk => ⟨?_, ?_⟩⟩⟩, ?_⟩
    · obtain ⟨hj, hk⟩ := hw.1.2.2.1.1 p h
      rw [atRow ⟨p.1, hj⟩, atRow ⟨p.2, hk⟩]
      exact ⟨⟨⟨hj, hk⟩, hca ⟨p.1, hj⟩ ⟨p.2, hk⟩ h⟩, arc ⟨p.1, hj⟩ ⟨p.2, hk⟩ h⟩
    · rw [atRow ⟨j, hj⟩, List.getD_eq_getElem _ _ hj]
      obtain ⟨h₁, h₂⟩ := hw.1.2.1 _ (List.get_mem _ ⟨j, hj⟩)
      refine ⟨h₁, fun o ho => ⟨⟨h₂ o ho, fun m hm => two (j := ⟨j, hj⟩) ho hm⟩, ?_⟩⟩
      obtain ⟨l, rfl⟩ := List.get_of_mem ho
      rw [show e ⟨j, hj⟩ = ⟨⟨j, hj⟩, l⟩ from e.apply_symm_apply ⟨⟨j, hj⟩, l⟩]
      exact hs.1 _
    · rw [atRow ⟨j, hj⟩, atRow ⟨k, hk⟩]
      by_cases h : j = k
      · exact .inl (.inl h)
      by_cases ht : b ⟨j, hj⟩ = b ⟨k, hk⟩
      · refine .inr ⟨fun ha => ?_, fun hc => h (congrArg Fin.val (inj _ _ ht hc))⟩
        have pos (r) : 0 < opLength i.1.1 r := by rw [unitTime hw.1]; decide
        exact (hs.2.1 _ _ (fun he => h (congrArg (fun p => p.1.val) he)) ha (pos _) (pos _)).elim
          (fun h => (inc _ _ h).ne ht) fun h => (inc _ _ h).ne' ht
      · exact .inl (.inr ht)
    · rw [atRow ⟨j, hj⟩, atRow ⟨k, hk⟩]
      by_cases hc : c ⟨j, hj⟩ = c ⟨k, hk⟩
      · by_cases ht : b ⟨j, hj⟩ < b ⟨k, hk⟩
        · obtain ⟨l, hl, le⟩ := link _ _ hc ht
          exact .inr ⟨_, hl, rfl, by rw [atRow l]; exact le⟩
        · exact .inl (.inr (not_lt.mp ht))
      · exact .inl (.inl hc)
    · refine (total hw.1 fun j => (entry s j).2.2).ge.trans (le_trans ?_ hc)
      refine Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)
      rw [atRow p.1]
      exact (hb p.1).2.trans_eq (congrArg t (e.apply_symm_apply p))
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨hcn j, (two (List.get_mem _ (e j).2) (hs.1 (e j))).elim (·.trans_le (by decide)) (·.le),
      (hb j).1⟩

/-- **`PMPM2|chains; p_i=1|Σw_iC_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem mpmParallelTwoMachinesUnitChainsWeightedCompletion_mem_NP :
    mpmParallelTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧
      MPMParallelTwoMachinesUnitChainsWeightedCompletionFeasible i)
    (polyCanonical_prod (polyCanonical_prod (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn (polyCanonical_list cn)))) cn))
      (polyCanonical_list (polyCanonical_prod cn cn))) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_prod (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn (polyDecodable_list dn)))) dn))
      (polyDecodable_list (polyDecodable_prod dn dn))) (polyDecodable_list dn))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
    (fun x => ?_) polyRaw_check (fun _ _ => sound)
    (Polynomial.X * (10 * (Polynomial.X + 2) + 5)) fun i h => ?_
  · cases h : bitDecode (α := Input) x <;>
      simp [mpmParallelTwoMachinesUnitChainsWeightedCompletionDec, h]
  obtain ⟨s, hs, hl, small⟩ := complete h.1 h.2
  have hn : count i ≤ (bitEncode i).length := (PolyRaw.length_le_encode_list _).trans
    ((PolyRaw.length_encode_fst_le i.1.1.2).trans ((PolyRaw.length_encode_snd_le i.1.1).trans
      ((PolyRaw.length_encode_fst_le i.1).trans (PolyRaw.length_encode_fst_le i))))
  have size (m : ℕ) (h : m ≤ count i + 2) : (bitEncode m).length ≤ (bitEncode i).length + 2 := by
    have := Cslib.Complexity.PolyTimeKit.size_le_self m
    rw [BinaryNatEncoding.length_bitEncode]
    omega
  refine ⟨s, hs, (PolyRaw.length_encode_list_le s (5 * ((bitEncode i).length + 2) + 2)
    fun r hr => ?_).trans ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := small r hr
    have := size r.1 (by omega)
    have := size r.2.1 (by omega)
    have := size r.2.2 (by omega)
    rw [PolyRaw.length_encode_prod r, PolyRaw.length_encode_prod r.2]
    omega
  · rw [hl]
    refine (Nat.mul_le_mul_right _ hn).trans_eq ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    ring

end MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion
