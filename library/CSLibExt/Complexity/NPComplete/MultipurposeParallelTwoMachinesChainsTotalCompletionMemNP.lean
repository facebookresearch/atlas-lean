/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Two-machine multipurpose scheduling with chains and total completion time belongs to NP

The witness supplies a schedule, completion times, prefix sums and the strict reachability
relation. Along each arc the start time strictly increases, so the last-arc recursion uniquely
determines reachability. Testing covers in this relation allows redundant precedence arcs.
The indices in the witness are checked to cover exactly the jobs, including when there are none.

The verifier is built compositionally on decoded values. Its implementation on bit strings
checks both decoders and uses frame lookups and bounded scans, never a loop of length `K`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion

open BitstringEncoding DecodedInputTests
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit
open Readable (input)
open MultiPurposeJobShopThreeJobs (Operation opLength eligible)
open MultipurposeParallelTwoMachinesChainsMakespan
  (MultipurposeParallelTwoMachinesChainsMakespanInstance WellFormed IsChains)
open MultipurposeParallelPrecedenceTotalCompletion
  (MultipurposeParallelPrecedenceTotalCompletionFeasible)
open UnitFlowShopPrecedenceMakespan (Prec)
open MultiprocessorTaskFlowShopTreeLateness (ImmediatePredecessor)

/-! ### Certificate and local constraints -/

private abbrev Input := MultipurposeParallelTwoMachinesChainsMakespanInstance

/-- Machine, start, finish, inclusive prefix sum and reachable jobs. -/
private abbrev Row := ℕ × ℕ × ℕ × ℕ × List ℕ

/-- The number of jobs, their indices and a table of rows indexed by job. -/
private abbrev Cert := ℕ × List ℕ × List Row

private def row (c : Cert) (j : ℕ) : Row := c.2.2.getD j (0, 0, 0, 0, [])
private def mach (c : Cert) (j : ℕ) := (row c j).1
private def start (c : Cert) (j : ℕ) := (row c j).2.1
private def finish (c : Cert) (j : ℕ) := (row c j).2.2.1
private def total (c : Cert) (j : ℕ) := (row c j).2.2.2.1
private def reaches (c : Cert) (j k : ℕ) := k ∈ (row c j).2.2.2.2
private def op (i : Input) (j : ℕ) := (i.1.2.1.getD j []).getD 0 (0, [])

private def indices (n : ℕ) (l : List ℕ) : Prop :=
  (n = 0 ∨ ∃ j ∈ l, j + 1 = n) ∧ (∀ j ∈ l, j < n ∧ (j = 0 ∨ ∃ k ∈ l, k + 1 = j))

private def shape (i : Input) (c : Cert) : Prop :=
  i.1.1 = 2 ∧ i.1.2.1.length = c.1 ∧ indices c.1 c.2.1 ∧
    (∀ job ∈ i.1.2.1, job.length = 1 ∧ ∀ o ∈ job, 0 < o.1 ∧ ∀ m ∈ o.2, 1 ≤ m ∧ m ≤ i.1.1) ∧
    ∀ e ∈ i.2, e.1 < c.1 ∧ e.2 < c.1

private def schedule (i : Input) (c : Cert) : Prop :=
  ∀ j ∈ c.2.1, mach c j ∈ (op i j).2 ∧ start c j + (op i j).1 = finish c j ∧
    total c j ≤ i.1.2.2 ∧ (j = 0 → total c j = finish c j) ∧
    ∀ k ∈ c.2.1, (k + 1 = j → total c k + finish c j = total c j) ∧
      ((j, k) ∈ i.2 → finish c j ≤ start c k) ∧
      (¬ j = k → mach c j = mach c k → finish c j ≤ start c k ∨ finish c k ≤ start c j)

private def closure (i : Input) (c : Cert) : Prop :=
  ∀ j ∈ c.2.1, ∀ k ∈ c.2.1, reaches c j k ↔
    (j, k) ∈ i.2 ∨ ∃ b ∈ c.2.1, reaches c j b ∧ (b, k) ∈ i.2

private def cover (c : Cert) (j k : ℕ) : Prop :=
  reaches c j k ∧ ∀ b ∈ c.2.1, ¬ (reaches c j b ∧ reaches c b k)

private def chains (c : Cert) : Prop :=
  ∀ j ∈ c.2.1, ∀ a ∈ c.2.1, ∀ b ∈ c.2.1,
    (cover c j a → cover c j b → a = b) ∧ (cover c a j → cover c b j → a = b)

private def accepts (i : Input) (c : Cert) : Prop :=
  shape i c ∧ schedule i c ∧ closure i c ∧ chains c

private theorem testsIndices {A : Type} [BitstringEncoding A] {n : A → ℕ} {l : A → List ℕ}
    (hn : Readable n) (hl : Readable l) : Test (fun a => indices (n a) (l a)) := by
  unfold indices
  apply Test.and
  · apply Test.or (Test.eq hn (.const 0))
    apply Test.ex hl
    exact Test.eq (input.snd.add (.const 1)) hn.lift
  · apply Test.all hl
    apply Test.and (Test.lt input.snd hn.lift)
    apply Test.or (Test.eq input.snd (.const 0))
    apply Test.ex hl.lift
    exact Test.eq (input.snd.add (.const 1)) input.fst.snd

private theorem testsShape : Test (fun p : Input × Cert => shape p.1 p.2) := by
  have hi := (input (Γ := Input × Cert)).fst
  have hc := (input (Γ := Input × Cert)).snd
  unfold shape
  apply Test.and (Test.eq hi.fst.fst (.const 2))
  apply Test.and (Test.eq hi.fst.snd.fst.len hc.fst)
  apply Test.and (testsIndices hc.fst hc.snd.fst)
  apply Test.and
  · apply Test.all hi.fst.snd.fst
    apply Test.and (Test.eq input.snd.len (.const 1))
    apply Test.all input.snd
    apply Test.and (Test.lt (.const 0) input.snd.fst)
    apply Test.all input.snd.snd
    exact (Test.le (.const 1) input.snd).and (Test.le input.snd hi.fst.fst.lift.lift.lift)
  · apply Test.all hi.snd
    exact (Test.lt input.snd.fst hc.fst.lift).and (Test.lt input.snd.snd hc.fst.lift)

private theorem readsRow {A : Type} [BitstringEncoding A] {c : A → Cert} {j : A → ℕ}
    (hc : Readable c) (hj : Readable j) : Readable (fun a => row (c a) (j a)) :=
  hc.snd.snd.get hj (0, 0, 0, 0, [])

private theorem testsSchedule : Test (fun p : Input × Cert => schedule p.1 p.2) := by
  unfold schedule mach start finish total op
  apply Test.all input.snd.snd.fst
  have h := input (Γ := (Input × Cert) × ℕ)
  have r := readsRow h.fst.snd h.snd
  have o := (h.fst.fst.fst.snd.fst.get h.snd []).get (.const 0) (0, [])
  apply Test.and (Test.mem r.fst o.snd)
  apply Test.and (Test.eq (r.snd.fst.add o.fst) r.snd.snd.fst)
  apply Test.and (Test.le r.snd.snd.snd.fst h.fst.fst.fst.snd.snd)
  apply Test.and ((Test.eq h.snd (.const 0)).imp (Test.eq r.snd.snd.snd.fst r.snd.snd.fst))
  apply Test.all h.fst.snd.snd.fst
  have t := readsRow (A := ((Input × Cert) × ℕ) × ℕ) h.fst.snd.lift input.snd
  apply Test.and ((Test.eq (input.snd.add (.const 1)) h.snd.lift).imp
    (Test.eq (t.snd.snd.snd.fst.add r.snd.snd.fst.lift) r.snd.snd.snd.fst.lift))
  apply Test.and (Test.imp (Checks.edge h.fst.fst.snd.lift h.snd.lift input.snd)
    (Test.le r.snd.snd.fst.lift t.snd.fst))
  exact (Test.eq h.snd.lift input.snd).not.imp <| (Test.eq r.fst.lift t.fst).imp <|
    (Test.le r.snd.snd.fst.lift t.snd.fst).or (Test.le t.snd.snd.fst r.snd.fst.lift)

private theorem testsReach {A : Type} [BitstringEncoding A] {c : A → Cert} {j k : A → ℕ}
    (hc : Readable c) (hj : Readable j) (hk : Readable k) :
    Test (fun a => reaches (c a) (j a) (k a)) :=
  Test.mem hk (readsRow hc hj).snd.snd.snd.snd

private theorem testsClosure : Test (fun p : Input × Cert => closure p.1 p.2) := by
  unfold closure
  apply Test.all input.snd.snd.fst
  apply Test.all input.fst.snd.snd.fst
  have h := input (Γ := ((Input × Cert) × ℕ) × ℕ)
  have hc := h.fst.fst.snd
  have edges := h.fst.fst.fst.snd
  have j := h.fst.snd
  have k := h.snd
  have lhs := testsReach hc j k
  have rhs := Test.or (Checks.edge edges j k) (Test.ex hc.snd.fst
    (R := fun p b => reaches p.1.1.2 p.1.2 b ∧ (b, p.2) ∈ p.1.1.1.2)
    ((testsReach hc.lift j.lift input.snd).and (Checks.edge edges.lift input.snd k.lift)))
  simp only [iff_iff_implies_and_implies]
  exact (lhs.imp rhs).and (rhs.imp lhs)

private theorem testsCover {A : Type} [BitstringEncoding A] {c : A → Cert} {j k : A → ℕ}
    (hc : Readable c) (hj : Readable j) (hk : Readable k) :
    Test (fun a => cover (c a) (j a) (k a)) := by
  unfold cover
  apply Test.and (testsReach hc hj hk)
  apply Test.all hc.snd.fst
  exact ((testsReach hc.lift hj.lift input.snd).and
    (testsReach hc.lift input.snd hk.lift)).not

private theorem testsChains : Test (fun p : Input × Cert => chains p.2) := by
  unfold chains
  apply Test.all input.snd.snd.fst
  apply Test.all input.fst.snd.snd.fst
  apply Test.all input.fst.fst.snd.snd.fst
  have h := input (Γ := (((Input × Cert) × ℕ) × ℕ) × ℕ)
  have hc := h.fst.fst.fst.snd
  have hj := h.fst.fst.snd
  have ha := h.fst.snd
  have hb := h.snd
  exact ((testsCover hc hj ha).imp ((testsCover hc hj hb).imp (Test.eq ha hb))).and
    ((testsCover hc ha hj).imp ((testsCover hc hb hj).imp (Test.eq ha hb)))

/-! ### Job indices, reachability and chains -/

private abbrev Job (i : Input) := Fin i.1.2.1.length
private def domain (i : Input) (c : Cert) := ∀ j, j ∈ c.2.1 ↔ j < i.1.2.1.length

variable {i : Input} {c : Cert}

private theorem shape.domain (h : shape i c) : domain i c := by
  obtain ⟨-, hn, ⟨last, prev⟩, -⟩ := h
  intro j
  rw [hn]
  refine ⟨fun hj => (prev j hj).1, fun hj => ?_⟩
  rcases last with he | ⟨m, hm, he⟩
  · omega
  have hjm : j ≤ m := by omega
  exact Nat.decreasingInduction (motive := fun k _ => k ∈ c.2.1) (fun k _ ih => by
    rcases (prev (k + 1) ih).2 with h0 | ⟨a, ha, h⟩
    · omega
    exact Nat.succ.inj h ▸ ha) hm hjm

private theorem domain.all {p : ℕ → Prop} (h : domain i c) :
    (∀ j ∈ c.2.1, p j) ↔ ∀ j : Job i, p j :=
  ⟨fun a j => a j ((h j).2 j.isLt), fun a j hj => a ⟨j, (h j).1 hj⟩⟩

private theorem domain.ex {p : ℕ → Prop} (h : domain i c) :
    (∃ j ∈ c.2.1, p j) ↔ ∃ j : Job i, p j := by
  constructor
  · rintro ⟨j, hj, hp⟩
    exact ⟨⟨j, (h j).1 hj⟩, hp⟩
  · rintro ⟨j, hp⟩
    exact ⟨j, (h j).2 j.isLt, hp⟩

private abbrev path (i : Input) : Job i → Job i → Prop := Relation.TransGen (Prec i.2)

private theorem closure_iff (hd : domain i c) : closure i c ↔
    ∀ j k : Job i, reaches c j k ↔ Prec i.2 j k ∨ ∃ b : Job i, reaches c j b ∧ Prec i.2 b k := by
  simp only [closure, hd.all, hd.ex, Prec]

private theorem closure_of_path (hd : domain i c)
    (hr : ∀ j k : Job i, reaches c j k ↔ path i j k) : closure i c := by
  rw [closure_iff hd]
  intro j k
  simp only [hr]
  constructor
  · intro h
    cases h with
    | single e => exact .inl e
    | tail p e => exact .inr ⟨_, p, e⟩
  · rintro (e | ⟨_, p, e⟩)
    · exact .single e
    · exact .tail p e

/-- Recursing on the last arc decreases the start time, ruling out spurious paths even if the
certificate supplies arbitrary rows. -/
private theorem path_of_closure (hd : domain i c) (hc : closure i c)
    (lt : ∀ j k : Job i, Prec i.2 j k → start c j < start c k) (j k : Job i) :
    reaches c j k ↔ path i j k := by
  have recStep := (closure_iff hd).mp hc
  constructor
  · generalize he : start c k = t
    induction t using Nat.strong_induction_on generalizing k with
    | ind t ih =>
      intro h
      rcases (recStep j k).mp h with e | ⟨b, hb, e⟩
      · exact .single e
      · exact .tail (ih _ (he ▸ lt b k e) b rfl hb) e
  · intro h
    induction h with
    | single e => exact (recStep _ _).mpr (.inl e)
    | tail _ e ih => exact (recStep _ _).mpr (.inr ⟨_, ih, e⟩)

private theorem chains_iff (hd : domain i c)
    (hr : ∀ j k : Job i, reaches c j k ↔ path i j k) : chains c ↔ IsChains i := by
  have cov (j k : Job i) : cover c j k ↔ ImmediatePredecessor i.2 j k := by
    simp only [cover, hd.all, hr, path, ImmediatePredecessor]
  simp only [chains, hd.all, cov, IsChains, ← Fin.ext_iff, forall_and]

/-! ### Relating rows to the unique operations -/

private def singleOp (i : Input) := ∀ job ∈ i.1.2.1, job.length = 1

private def jobsEquiv (h : singleOp i) : Job i ≃ Operation i.1 where
  toFun j := ⟨j, ⟨0, by rw [h _ (List.get_mem _ j)]; exact Nat.zero_lt_one⟩⟩
  invFun t := t.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j, k⟩
    have hk := h _ (List.get_mem _ j)
    have he : k.val = 0 := by omega
    exact congrArg (Sigma.mk j) (Fin.ext he.symm)

private theorem op_get (h : singleOp i) (j : Job i) :
    op i j = (i.1.2.1.get j).get ((jobsEquiv h j).2) := by
  unfold op
  rw [List.getD_eq_getElem _ _ j.isLt]
  exact List.getD_eq_getElem _ _ (jobsEquiv h j).2.isLt

private theorem op_eq (h : singleOp i) (t : Operation i.1) :
    op i t.1 = (opLength i.1 t, eligible i.1 t) := by
  obtain ⟨j, rfl⟩ := (jobsEquiv h).surjective t
  exact op_get h j

private theorem sum_jobs (h : singleOp i) (f : Operation i.1 → ℕ) (g : ℕ → ℕ)
    (he : ∀ j : Job i, f (jobsEquiv h j) = g j) :
    ∑ t, f t = ∑ j ∈ Finset.range i.1.2.1.length, g j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv (jobsEquiv h) _ _ fun j => (he j).symm).symm

private theorem schedule_sum (hd : domain i c) (hs : schedule i c) :
    ∑ j ∈ Finset.range i.1.2.1.length, finish c j ≤ i.1.2.2 := by
  have eq (j : ℕ) (hj : j < i.1.2.1.length) :
      ∑ k ∈ Finset.range (j + 1), finish c k = total c j := by
    induction j with
    | zero => simpa using ((hs 0 ((hd 0).2 hj)).2.2.2.1 rfl).symm
    | succ j ih =>
      have hj' : j < i.1.2.1.length := by omega
      rw [Finset.sum_range_succ, ih hj']
      exact ((hs _ ((hd _).2 hj)).2.2.2.2 j ((hd j).2 hj')).1 rfl
  generalize hn : i.1.2.1.length = n
  cases n with
  | zero => simp
  | succ j =>
    have hj : j < i.1.2.1.length := by omega
    rw [eq j hj]
    exact (hs _ ((hd _).2 hj)).2.2.1

private theorem sound (h : accepts i c) :
    WellFormed i ∧ MultipurposeParallelPrecedenceTotalCompletionFeasible i := by
  obtain ⟨hw, hs, hc, hch⟩ := h
  have hd := hw.domain
  obtain ⟨hm, hn, -, hjobs, harcs⟩ := hw
  have one : singleOp i := fun job hj => (hjobs job hj).1
  have entry (j : Job i) := hs j ((hd j).2 j.isLt)
  have pair (j k : Job i) := (entry j).2.2.2.2 k ((hd k).2 k.isLt)
  have pos (j : Job i) : 0 < (op i j).1 := by
    rw [op_get one j]
    exact ((hjobs _ (List.get_mem _ j)).2 _ (List.get_mem _ _)).1
  have lt (j k : Job i) (e : Prec i.2 j k) : start c j < start c k := by
    have h₁ := pos j
    have h₂ := (entry j).2.1
    have h₃ := (pair j k).2.1 e
    omega
  have inc {j k : Job i} (p : path i j k) : start c j < start c k := by
    induction p with
    | single e => exact lt _ _ e
    | tail _ e ih => exact ih.trans (lt _ _ e)
  have eq (t : Operation i.1) : start c t.1 + opLength i.1 t = finish c t.1 := by
    have he := (entry t.1).2.1
    rw [op_eq one t] at he
    exact he
  refine ⟨⟨⟨hm, ?_, ?_, ?_⟩, ?_, ⟨?_, fun _ p => (lt_irrefl _ (inc p))⟩,
    (chains_iff hd (path_of_closure hd hc lt)).mp hch⟩,
    fun t => mach c t.1, fun t => start c t.1, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro job hj he
    simpa [he] using one job hj
  · intro job hj o ho
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ho
    have ha := (entry j).1
    rw [op_eq one ⟨j, k⟩] at ha
    exact List.ne_nil_of_mem ha
  · exact fun job hj o ho => ((hjobs job hj).2 o ho).2
  · exact fun job hj => ⟨one job hj, fun o ho => ((hjobs job hj).2 o ho).1⟩
  · rw [hn]
    exact harcs
  · intro t
    have ha := (entry t.1).1
    rw [op_eq one t] at ha
    exact ha
  · intro t u hne he _ _
    have hu : ¬ t.1.val = u.1.val := fun hh => hne ((jobsEquiv one).symm.injective (Fin.ext hh))
    rw [eq, eq]
    exact (pair t.1 u.1).2.2 hu he
  · intro j k k' hnext
    have hk := one _ (List.get_mem _ j)
    omega
  · intro t u e
    rw [eq]
    exact (pair t.1 u.1).2.1 e
  · rw [sum_jobs one _ (finish c) (fun j => eq (jobsEquiv one j))]
    exact schedule_sum hd hs

/-! ### Constructing a short certificate -/

private theorem range_indices (n : ℕ) : indices n (List.range n) := by
  simp only [indices, List.mem_range]
  constructor
  · cases n with
    | zero => exact .inl rfl
    | succ m => exact .inr ⟨m, by omega, rfl⟩
  · intro j hj
    refine ⟨hj, ?_⟩
    cases j with
    | zero => exact .inl rfl
    | succ k => exact .inr ⟨k, by omega, rfl⟩

/-- Bounds needed only for a witness constructed from a schedule. -/
private def small (i : Input) (c : Cert) : Prop :=
  c.1 = i.1.2.1.length ∧ c.2.1 = List.range c.1 ∧ c.2.2.length = c.1 ∧
    ∀ r ∈ c.2.2, r.1 ≤ 2 ∧ r.2.1 ≤ i.1.2.2 ∧ r.2.2.1 ≤ i.1.2.2 ∧
      r.2.2.2.1 ≤ i.1.2.2 ∧ r.2.2.2.2.length ≤ c.1 ∧ ∀ j ∈ r.2.2.2.2, j < c.1

private theorem complete (hw : WellFormed i)
    (hf : MultipurposeParallelPrecedenceTotalCompletionFeasible i) :
    ∃ c, accepts i c ∧ small i c := by
  classical
  obtain ⟨⟨hm, -, -, hmach⟩, hjobs, ⟨harcs, -⟩, hch⟩ := hw
  obtain ⟨a, σ, ⟨ha, sep, -⟩, prec, bound⟩ := hf
  have one : singleOp i := fun job hj => (hjobs job hj).1
  let e := jobsEquiv one
  let n := i.1.2.1.length
  let endAt (j : ℕ) := if h : j < n then σ (e ⟨j, h⟩) + opLength i.1 (e ⟨j, h⟩) else 0
  have he (j : Job i) : endAt j = σ (e j) + opLength i.1 (e j) := by
    simp [endAt, n]
  let running (j : ℕ) := ∑ k ∈ Finset.range (j + 1), endAt k
  have hsum : ∑ k ∈ Finset.range n, endAt k ≤ i.1.2.2 := by
    rw [← sum_jobs one (fun t => σ t + opLength i.1 t) endAt (fun j => (he j).symm)]
    exact bound
  have hrun (j : Job i) : running j ≤ i.1.2.2 :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)) hsum
  let succs (j : Job i) := ((List.finRange n).filter fun k => decide (path i j k)).map Fin.val
  let rows (j : Job i) : Row := (a (e j), σ (e j), endAt j, running j, succs j)
  let w : Cert := (n, List.range n, List.ofFn rows)
  have hd : domain i w := fun _ => List.mem_range
  have hr (j : Job i) : row w j = rows j := by
    have hj : j.val < (List.ofFn rows).length := by simp
    unfold row
    rw [show w.2.2 = List.ofFn rows from rfl, List.getD_eq_getElem _ _ hj, List.getElem_ofFn]
  have hrch (j k : Job i) : reaches w j k ↔ path i j k := by
    unfold reaches
    rw [hr]
    change k.val ∈ succs j ↔ _
    simp [succs, List.mem_finRange, ← Fin.ext_iff]
  have hop (j : Job i) : op i j = (opLength i.1 (e j), eligible i.1 (e j)) := op_eq one (e j)
  have pos (j : Job i) : 0 < opLength i.1 (e j) :=
    (hjobs _ (List.get_mem _ j)).2 _ (List.get_mem _ (e j).2)
  refine ⟨w, ⟨⟨hm, rfl, range_indices n, ?_, harcs⟩, ?_, closure_of_path hd hrch,
    (chains_iff hd hrch).mpr hch⟩, ?_⟩
  · exact fun job hj => ⟨one job hj, fun o ho => ⟨(hjobs job hj).2 o ho, hmach job hj o ho⟩⟩
  · simp only [schedule, hd.all, mach, start, finish, total, hr, rows, hop]
    intro j
    refine ⟨ha (e j), (he j).symm, hrun j, ?_, ?_⟩
    · intro hj
      simp [running, hj]
    · intro k
      refine ⟨?_, ?_, ?_⟩
      · intro hkj
        unfold running
        rw [Finset.sum_range_succ endAt j.val, hkj]
      · rw [he]
        exact prec (e j) (e k)
      · intro hne hsame
        rw [he, he]
        exact sep (e j) (e k) (fun h => hne (congrArg Fin.val (e.injective h))) hsame
          (pos j) (pos k)
  · refine ⟨rfl, rfl, List.length_ofFn, ?_⟩
    intro r hr'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr'
    have hval : endAt j ≤ running j := by
      rw [show running j = _ from Finset.sum_range_succ endAt j.val]
      exact Nat.le_add_left _ _
    have hend := hval.trans (hrun j)
    have hm' := (hmach _ (List.get_mem _ j) _ (List.get_mem _ (e j).2) _ (ha (e j))).2
    rw [hm] at hm'
    refine ⟨hm', ?_, hend, hrun j, ?_, ?_⟩
    · rw [he] at hend
      exact (Nat.le_add_right _ _).trans hend
    · change (succs j).length ≤ n
      unfold succs
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    · intro k hk
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hk
      exact b.isLt

private theorem short {x : List Bool} (hx : bitDecode x = some i) (hs : small i c) :
    (bitEncode c).length ≤ 41 * (x.length + 2) ^ 3 := by
  let u := x.length + 2
  have hp := (decode_pair_fields hx).1
  have hn := decoded_middle_list_length_le hp
  have hk := (decode_pair_fields (decode_pair_fields hp).2).2
  have hK := length_normalizeNat_le (afterFrame (afterFrame (firstFrame x)))
  rw [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    Option.some.inj hk] at hK
  have := length_frames x
  have := length_afterFrame_le (firstFrame x)
  have := length_afterFrame_le (afterFrame (firstFrame x))
  obtain ⟨hc, hl, hr, hrows⟩ := hs
  have hnu : c.1 ≤ u := hc.le.trans (hn.trans (by omega))
  have hsize : c.1.size ≤ u := (size_le_self _).trans hnu
  have hlist := bounded_nat_list_encode_length_le c.2.1 u (by rw [hl, List.length_range]; exact hnu)
    (fun j hj => (List.mem_range.mp (hl ▸ hj)).trans_le hnu)
  have hrow (r : Row) (h : r ∈ c.2.2) : (bitEncode r).length ≤ 8 * u + 4 + u * (2 * u + 1) := by
    obtain ⟨hm, ha, hb, hd, ht, hv⟩ := hrows r h
    have hml := (size_le_self _).trans hm
    have hal := (Nat.size_le_size ha).trans hK
    have hbl := (Nat.size_le_size hb).trans hK
    have hdl := (Nat.size_le_size hd).trans hK
    have htl := bounded_nat_list_encode_length_le r.2.2.2.2 u (ht.trans hnu)
      fun j hj => (hv j hj).trans_le hnu
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have hrlen := (length_bitEncode_list_le hrow).trans (Nat.mul_le_mul_right _ (hr.le.trans hnu))
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  change _ ≤ 41 * u ^ 3
  have hu : 1 ≤ u := by omega
  have hu₂ := Nat.le_mul_of_pos_right u hu
  have hu₃ := Nat.le_mul_of_pos_right (u * u) hu
  nlinarith

/-- **`PMPM2|chains|ΣC_i` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeParallelTwoMachinesChainsTotalCompletion_mem_NP :
    multipurposeParallelTwoMachinesChainsTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyDecodable Input := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have hc : PolyDecodable Cert := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  refine mem_NP_of_checks (check := accepts)
    (good := fun i => WellFormed i ∧ MultipurposeParallelPrecedenceTotalCompletionFeasible i)
    hi hc (Polynomial.C 41 * (Polynomial.X + Polynomial.C 2) ^ 3) (fun x => ?_)
    (testsShape.and (testsSchedule.and (testsClosure.and testsChains)))
    (fun _ _ => sound) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Input) x <;>
      simp [multipurposeParallelTwoMachinesChainsTotalCompletionDec, hx]
  · obtain ⟨c, hc, hs⟩ := complete hg.1 hg.2
    exact ⟨c, hc, by simpa using short hx hs⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion
