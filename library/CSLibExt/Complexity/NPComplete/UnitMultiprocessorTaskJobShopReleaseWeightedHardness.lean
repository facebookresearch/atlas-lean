/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MULTIPROCESSOR-TASK JOB SHOP JMPT2|r_i;p_ij=1|Σw_iC_i is NP-complete

Source:
V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?",
Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8
(the dedicated case `J2|r_j, p_ij = 1|∑ w_j C_j`, recorded by Brucker and Knust as strongly
NP-hard);
P. Brucker and S. Knust, *Complexity results for scheduling problems*, online classification,
class `mpt_shop` (shop problems with multiprocessor tasks), Universität Osnabrück, which lists
`JMPT2|r_i; p_ij = 1|∑ w_i C_i` as minimal NP-hard in the strong sense, citing Timkovsky (1998);
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5,
Chapter 11 (the multiprocessor-task model).
-/
module

public import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeightedDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# MULTIPROCESSOR-TASK JOB SHOP JMPT2|r_i;p_ij=1|Σw_iC_i is NP-complete

INSTANCE: `m = 2` processors `M₁, M₂`; jobs `j`, each a chain of `n_j ≥ 1` multiprocessor tasks
`O_{j1}, …, O_{jn_j}` with unit processing times, where task `O_{jk}` requires simultaneously
all processors of a given nonempty set `μ_{jk} ⊆ {M₁, M₂}`; tasks requiring a common processor
cannot be processed simultaneously, and `O_{j,k+1}` cannot start before `O_{jk}` is completed;
for every job a release date `r_j ∈ ℤ₀⁺` and a weight `w_j ∈ ℤ₀⁺`; a bound `K`. QUESTION: is there
a schedule in which no job starts before its release date and whose total weighted completion
time `∑_j w_j C_j` is at most `K`, `C_j` being the completion time of the last task of `j`?

This is the multiprocessor-task job shop of Brucker (*Scheduling Algorithms*, Chapter 11: every
task occupies all processors of its set, tasks requiring a common processor are incompatible,
and every job is a chain of tasks) with release dates and weights. Brucker and Knust list
`JMPT2|r_i; p_ij = 1|∑ w_i C_i` as minimal NP-hard in the strong sense, citing Timkovsky (1998),
who proves the dedicated-processor case `J2|r_j, p_ij = 1|∑ w_j C_j` NP-hard in the strong sense:
that is the special case in which every task requires a single processor and consecutive tasks of
a job require different processors. Membership in NP: the start times are a certificate.

The instance, tasks, well-formedness and schedules are those of
`UnitMultiprocessorTaskJobShopMakespanDefs` (`JMPT2|p_ij = 1|C_max`): the instance
`UnitMultiPurposeJobShopInstance` (the number `m` of processors, the jobs as lists of their tasks,
each task given by the list of processors it requires, and in the last place the bound `K`), its
`WellFormed` (`m = 2`, every job has a task, every processor set is nonempty and lies in
`{1, 2}`) and `IsUnitMPTSchedule` (natural start times, tasks sharing a processor start at
different times, the tasks of a job in order). The release dates and weights are a list of pairs
`(r_j, w_j)`, one per job, in the order of the jobs. Binary encoding of all numbers (the problem
is NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

The module proves the hardness half of the NP-completeness described in `WantedExt/README.md`: a
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`). The theorem `unitMultiprocessorTaskJobShopReleaseWeighted_mem_NP`
proves the other half, membership in `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeighted

open BitstringEncoding Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open GraphColoring (GraphColoringInstance)
open GraphColoring.Hardness (gad reduceCol_range wellFormed_target colorable_target_iff
  convF_encodeE)
open GraphColoring.Transducer (convF isPolyTime_convF)
open KeyTheorems.PHCollapse (polyEncode)
open PolyRaw (fst snd snd_fst snd_snd pair const natAdd natMul natDiv natLt natEq rangeLength)

/-! ### Packing items into rows -/

-- A row lists three items, possibly with repetition.
private abbrev Row := ℕ × ℕ × ℕ

private def meets (j : ℕ) (r : Row) : Bool :=
  decide (j = r.1) || (decide (j = r.2.1) || decide (j = r.2.2))

private theorem meets_iff {j : ℕ} {r : Row} :
    meets j r = true ↔ j = r.1 ∨ j = r.2.1 ∨ j = r.2.2 := by
  simp [meets]

-- Some `k` of the items below `3 k` meet every row at most once.
private def Packable (k : ℕ) (rows : List Row) : Prop :=
  ∃ S ⊆ Finset.range (3 * k), S.card = k ∧
    ∀ r ∈ rows, (S.filter fun j => meets j r = true).card ≤ 1

-- Item `3 v + t` stands for the vertex `v` with the color `t`.
private def colorRows (k : ℕ) (es : List (ℕ × ℕ)) : List Row :=
  (List.range k).map (fun v => (3 * v, 3 * v + 1, 3 * v + 2)) ++
    es.flatMap fun e => (List.range 3).map fun t => (3 * e.1 + t, 3 * e.2 + t, 3 * e.2 + t)

private theorem packable_colorRows {k : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < k ∧ e.2 < k ∧ e.1 ≠ e.2) :
    Packable k (colorRows k es) ↔ ∃ c, ColProper c es := by
  have mem (r : Row) : r ∈ colorRows k es ↔ (∃ v < k, r = (3 * v, 3 * v + 1, 3 * v + 2)) ∨
      ∃ e ∈ es, ∃ t < 3, r = (3 * e.1 + t, 3 * e.2 + t, 3 * e.2 + t) := by
    simp [colorRows, eq_comm]
  constructor
  · rintro ⟨S, hS, hk, hr⟩
    have one {r : Row} (h : r ∈ colorRows k es) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S)
        (ha' : meets a r = true) (hb' : meets b r = true) : a = b :=
      Finset.card_le_one.1 (hr r h) a (Finset.mem_filter.2 ⟨ha, ha'⟩) b
        (Finset.mem_filter.2 ⟨hb, hb'⟩)
    have lt {j : ℕ} (hj : j ∈ S) : j / 3 < k := by
      have := Finset.mem_range.1 (hS hj)
      omega
    have surj : ∀ v < k, ∃ t : Fin 3, 3 * v + t ∈ S := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.surjOn_of_injOn_of_card_le (s := S) (t := Finset.range k)
        (fun j => j / 3) (fun j hj => by simpa using lt hj)
        (fun a ha b hb hab => one ((mem _).2 (.inl ⟨a / 3, lt ha, rfl⟩)) ha hb
          (by rw [meets_iff]; dsimp only; omega) (by rw [meets_iff]; dsimp only at hab ⊢; omega))
        (by simp [hk]) (by simpa using hv)
      exact ⟨⟨j % 3, by omega⟩, by simpa [Nat.div_add_mod] using hj⟩
    choose! c hc using surj
    refine ⟨c, fun e he hce => ?_⟩
    obtain ⟨h₁, h₂, hne⟩ := hb e he
    have hc₂ := hc _ h₂
    rw [← hce] at hc₂
    have := one ((mem _).2 (.inr ⟨e, he, c e.1, (c e.1).isLt, rfl⟩)) (hc _ h₁) hc₂
      (by simp [meets]) (by simp [meets])
    omega
  · rintro ⟨c, hc⟩
    refine ⟨(Finset.range k).image fun v => 3 * v + c v, ?_, ?_, fun r hr => ?_⟩
    · intro j hj
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hj
      have := Finset.mem_range.1 hv
      exact Finset.mem_range.2 (by omega)
    · rw [Finset.card_image_of_injective _ fun v w h => by omega, Finset.card_range]
    · rw [Finset.card_le_one]
      intro a ha b hb'
      obtain ⟨h₁, ha⟩ := Finset.mem_filter.1 ha
      obtain ⟨h₂, hb'⟩ := Finset.mem_filter.1 hb'
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h₁
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h₂
      rw [meets_iff] at ha hb'
      rcases (mem r).1 hr with ⟨u, -, rfl⟩ | ⟨e, he, t, ht, rfl⟩ <;> dsimp only at ha hb'
      · obtain rfl : v = w := by omega
        rfl
      · have hne := hc e he
        have key {x : ℕ} (h : 3 * x + (c x : ℕ) = 3 * e.1 + t ∨ 3 * x + (c x : ℕ) = 3 * e.2 + t ∨
            3 * x + (c x : ℕ) = 3 * e.2 + t) : (x = e.1 ∨ x = e.2) ∧ (c x : ℕ) = t := by omega
        obtain ⟨hv, hv'⟩ := key ha
        obtain ⟨hw, hw'⟩ := key hb'
        have hcc : c v = c w := Fin.ext (hv'.trans hw'.symm)
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
        · rfl
        · exact absurd hcc hne
        · exact absurd hcc.symm hne
        · rfl

/-! ### The shop of a packing problem -/

-- The job of item `j`: three tasks per row, the middle one on processor 1 if `j` meets the row.
private def chain (rows : List Row) (j : ℕ) : List (List ℕ) :=
  rows.flatMap fun r => [[1], if meets j r then [1] else [2], [2]]

-- The processor of task `p` of this job.
private def proc (rows : List Row) (j p : ℕ) : ℕ :=
  if p % 3 = 0 ∨ p % 3 = 1 ∧ meets j (rows.getD (p / 3) (0, 0, 0)) = true then 1 else 2

private theorem chain_spec (rows : List Row) (j : ℕ) : (chain rows j).length = 3 * rows.length ∧
    ∀ p < 3 * rows.length, (chain rows j).getD p [] = [proc rows j p] := by
  induction rows with
  | nil => simp [chain]
  | cons r rows ih =>
    have e : chain (r :: rows) j =
      [1] :: (if meets j r then [1] else [2]) :: [2] :: chain rows j := rfl
    rw [e]
    refine ⟨by simp [ih.1]; omega, fun p hp => ?_⟩
    rcases p with _ | _ | _ | p
    · rfl
    · by_cases h : meets j r = true <;> simp [proc, h]
    · rfl
    · have h := ih.2 p (by rw [List.length_cons] at hp; omega)
      have e₁ : (p + 1 + 1 + 1) % 3 = p % 3 := by omega
      have e₂ : (p + 1 + 1 + 1) / 3 = p / 3 + 1 := by omega
      simpa [proc, e₁, e₂] using h

private theorem proc_cases (rows : List Row) (j p : ℕ) :
    p % 3 = 0 ∧ proc rows j p = 1 ∨ p % 3 = 2 ∧ proc rows j p = 2 ∨ p % 3 = 1 ∧
      (proc rows j p = 1 ∧ meets j (rows.getD (p / 3) (0, 0, 0)) = true ∨ proc rows j p = 2) := by
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
  · simp [proc, h]
  · by_cases hm : meets j (rows.getD (p / 3) (0, 0, 0)) = true <;> simp only [proc, h, hm] <;> simp
  · simp [proc, h]

-- The number of tasks of the clock job.
private def span (k m : ℕ) : ℕ := 4 * k * m + 22 * k * k * m

-- Task `t` of the clock job. The first `4 k m` tasks make `2 m` turns of `2 k` tasks. Even turns
-- leave processor 1 free in their first `k + 1` slots, and odd turns leave processor 2 free.
private def tick (k m t : ℕ) : List ℕ :=
  if decide (t < 4 * k * m) && decide (t / (2 * k) % 2 = 1) then [1]
  else if decide (t < 4 * k * m) && decide (t % (2 * k) < k + 1) then [2] else [1, 2]

private theorem notMem_tick {k m t i : ℕ} (hi : i = 1 ∨ i = 2) : i ∉ tick k m t ↔
    t < 4 * k * m ∧ t / (2 * k) % 2 + 1 = i ∧ (i = 1 → t % (2 * k) < k + 1) := by
  unfold tick
  split
  · rcases hi with rfl | rfl <;> simp_all
  · split <;> rcases hi with rfl | rfl <;> simp_all

-- The time that the bound leaves to the jobs of the items. Only `2 k` of these `3 k` jobs can end
-- after the clock job.
private def slack (k m : ℕ) : ℕ := 2 * k * span k m + 22 * k * k * m

-- The clock job comes first. It is so heavy that it must run without a pause.
private def shop (k : ℕ) (rows : List Row) : UnitMultiprocessorTaskJobShopReleaseWeightedInstance :=
  let m := rows.length
  ((2, (List.range (span k m)).map (tick k m) :: (List.range (3 * k)).map (chain rows),
      (slack k m + 1) * span k m + slack k m),
    (0, slack k m + 1) :: (List.range (3 * k)).map fun _ => (0, 1))

-- Start times `c` of the clock job and `τ j` of the job of item `j` that meet the bound.
private structure Sched (k : ℕ) (rows : List Row) (c : ℕ → ℕ) (τ : ℕ → ℕ → ℕ) : Prop where
  clock_lt : ∀ t, t + 1 < span k rows.length → c t < c (t + 1)
  job_lt : ∀ j < 3 * k, ∀ p, p + 1 < 3 * rows.length → τ j p < τ j (p + 1)
  clock_free : ∀ t < span k rows.length, ∀ j < 3 * k, ∀ p < 3 * rows.length, c t = τ j p →
    proc rows j p ∉ tick k rows.length t
  job_free : ∀ j < 3 * k, ∀ p < 3 * rows.length, ∀ j' < 3 * k, ∀ p' < 3 * rows.length,
    τ j p = τ j' p' → proc rows j p = proc rows j' p' → j = j' ∧ p = p'
  cost : (slack k rows.length + 1) * (c (span k rows.length - 1) + 1) +
    ∑ j ∈ Finset.range (3 * k), (τ j (3 * rows.length - 1) + 1) ≤
      (slack k rows.length + 1) * span k rows.length + slack k rows.length

-- The turn on which task `p` of the job of item `j` should run.
private def turn (rows : List Row) (j p : ℕ) : ℕ := 2 * (p / 3) + (proc rows j p - 1)

-- A job that keeps to turns of the right parity and ends with the last turn runs on schedule.
private theorem on_turn {n m : ℕ} {P u : ℕ → ℕ} (h₀ : P 0 = 0)
    (hP : ∀ p, p + 1 < n → P (p + 1) ≤ P p + 1) (hm : P (n - 1) + 1 = m)
    (hu : ∀ p, p + 1 < n → u p ≤ u (p + 1)) (hlt : ∀ p < n, u p < m)
    (hpar : ∀ p < n, u p % 2 = P p % 2) {p : ℕ} (hp : p < n) : u p = P p := by
  have mono {p q : ℕ} (hpq : p ≤ q) (hq : q < n) : u p + P q ≤ u q + P p := by
    induction q, hpq using Nat.le_induction with
    | base => rfl
    | succ q hpq ih =>
      have := ih (by omega)
      have := hP q hq
      have := hu q hq
      have := hpar q (by omega)
      have := hpar _ hq
      omega
  have := mono (Nat.zero_le p) hp
  have := mono (show p ≤ n - 1 by omega) (by omega)
  have := hlt (n - 1) (by omega)
  omega

-- Increasing start times grow by at least one per task.
private theorem add_le_of_lt {n : ℕ} {f : ℕ → ℕ} (hf : ∀ p, p + 1 < n → f p < f (p + 1))
    {p q : ℕ} (hpq : p ≤ q) (hq : q < n) : f p + (q - p) ≤ f q := by
  have h : MonotoneOn (fun p => (f p : ℤ) - p) (Set.Iio n) :=
    monotoneOn_of_le_add_one Set.ordConnected_Iio fun p _ _ hp => by have := hf p hp; grind
  have := h (hpq.trans_lt hq) hq hpq
  grind

private theorem eq_of_lt {n : ℕ} {f : ℕ → ℕ} (hf : ∀ p, p + 1 < n → f p < f (p + 1)) {p q : ℕ}
    (hp : p < n) (hq : q < n) (h : f p = f q) : p = q := by
  rcases le_total p q with hpq | hpq
  · have := add_le_of_lt hf hpq hq; omega
  · have := add_le_of_lt hf hpq hp; omega

section Soundness

variable {k : ℕ} {rows : List Row} {c : ℕ → ℕ} {τ : ℕ → ℕ → ℕ}

-- The weight of the clock job leaves it no idle time, and the bound leaves the slack to the rest.
private theorem Sched.clock_eq (h : Sched k rows c τ) (hs : 0 < span k rows.length) :
    (∀ t < span k rows.length, c t = t) ∧
      ∑ j ∈ Finset.range (3 * k), (τ j (3 * rows.length - 1) + 1) ≤ slack k rows.length := by
  have hcost := h.cost
  set L := span k rows.length
  set T := slack k rows.length
  have low (t : ℕ) (ht : t < L) : t ≤ c t := by
    have := add_le_of_lt h.clock_lt (Nat.zero_le t) ht
    omega
  have last : c (L - 1) + 1 = L := by
    have := low (L - 1) (by omega)
    by_contra hne
    have := Nat.mul_le_mul_left (T + 1) (show L + 1 ≤ c (L - 1) + 1 by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  refine ⟨fun t ht => ?_, ?_⟩
  · have := add_le_of_lt h.clock_lt (show t ≤ L - 1 by omega) (by omega)
    have := low t ht
    omega
  · rw [last] at hcost
    omega

-- A job that ends no later than the clock runs each of its tasks on its own turn.
private theorem Sched.turn_eq (h : Sched k rows c τ) (hs : 0 < span k rows.length) {j : ℕ}
    (hj : j < 3 * k) (hj' : τ j (3 * rows.length - 1) + 1 ≤ span k rows.length) :
    ∀ p < 3 * rows.length, τ j p / (2 * k) = turn rows j p ∧
      (proc rows j p = 1 → τ j p % (2 * k) < k + 1) := by
  have free (p : ℕ) (hp : p < 3 * rows.length) := by
    have := add_le_of_lt (h.job_lt j hj) (show p ≤ 3 * rows.length - 1 by omega) (by omega)
    exact (notMem_tick (by rcases proc_cases rows j p with h | h | h <;> omega)).1
      (h.clock_free _ (by omega) j hj p hp ((h.clock_eq hs).1 _ (by omega)))
  refine fun p hp => ⟨on_turn (n := 3 * rows.length) (m := 2 * rows.length) ?_ (fun p _ => ?_) ?_
    (fun p hp => Nat.div_le_div_right (h.job_lt j hj p hp).le) (fun p hp => ?_) (fun p hp => ?_)
    hp, (free p hp).2.2⟩
  · have := proc_cases rows j 0
    unfold turn
    omega
  · have := proc_cases rows j p
    have := proc_cases rows j (p + 1)
    unfold turn
    omega
  · have := proc_cases rows j (3 * rows.length - 1)
    unfold turn
    omega
  · refine Nat.div_lt_of_lt_mul ((free p hp).1.trans_eq ?_)
    ring
  · have := (free p hp).2.1
    have := proc_cases rows j p
    unfold turn
    omega

-- The jobs that end no later than the clock share `k + 1` slots on the first turn of each row.
private theorem Sched.share (h : Sched k rows c τ) (hs : 0 < span k rows.length) {S : Finset ℕ}
    (hS : ∀ j ∈ S, j < 3 * k ∧ τ j (3 * rows.length - 1) + 1 ≤ span k rows.length)
    {r : Row} (hr : r ∈ rows) : S.card + (S.filter fun j => meets j r = true).card ≤ k + 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
  let job : ℕ ⊕ ℕ → ℕ := Sum.elim id id
  let pos : ℕ ⊕ ℕ → ℕ := Sum.elim (fun _ => 3 * i) fun _ => 3 * i + 1
  have spec : ∀ u ∈ S.disjSum (S.filter fun j => meets j rows[i] = true), job u ∈ S ∧
      pos u < 3 * rows.length ∧ proc rows (job u) (pos u) = 1 ∧ pos u / 3 = i := by
    rintro (j | j) hj
    · exact ⟨Finset.inl_mem_disjSum.1 hj, by simp only [pos, Sum.elim_inl]; omega,
        by simp [pos, proc], by simp [pos]⟩
    · obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 (Finset.inr_mem_disjSum.1 hj)
      have e : (3 * i + 1) / 3 = i := by omega
      exact ⟨h₁, by simp only [pos, Sum.elim_inr]; omega,
        by simp [pos, job, proc, e, List.getElem?_eq_getElem hi, h₂], by simp only [pos]; exact e⟩
  rw [← Finset.card_disjSum]
  refine (Finset.card_le_card_of_injOn (t := Finset.range (k + 1))
    (fun u => τ (job u) (pos u) % (2 * k)) (fun u hu => ?_) fun u hu v hv huv => ?_).trans
    (Finset.card_range _).le
  · obtain ⟨h₁, h₂, h₃, -⟩ := spec u hu
    exact Finset.mem_coe.2 (Finset.mem_range.2
      ((h.turn_eq hs (hS _ h₁).1 (hS _ h₁).2 _ h₂).2 h₃))
  · obtain ⟨hu₁, hu₂, hu₃, hu₄⟩ := spec u hu
    obtain ⟨hv₁, hv₂, hv₃, hv₄⟩ := spec v hv
    have eu := (h.turn_eq hs (hS _ hu₁).1 (hS _ hu₁).2 _ hu₂).1
    have ev := (h.turn_eq hs (hS _ hv₁).1 (hS _ hv₁).2 _ hv₂).1
    rw [turn, hu₃, hu₄] at eu
    rw [turn, hv₃, hv₄] at ev
    have he : τ (job u) (pos u) = τ (job v) (pos v) := by
      rw [← Nat.div_add_mod (τ (job u) (pos u)) (2 * k),
        ← Nat.div_add_mod (τ (job v) (pos v)) (2 * k), eu, ev]
      exact congrArg _ huv
    obtain ⟨e₁, e₂⟩ := h.job_free _ (hS _ hu₁).1 _ hu₂ _ (hS _ hv₁).1 _ hv₂ he (hu₃.trans hv₃.symm)
    rcases u with u | u <;> rcases v with v | v
    · exact congrArg Sum.inl e₁
    · exact absurd e₂ (Nat.succ_ne_self _).symm
    · exact absurd e₂ (Nat.succ_ne_self _)
    · exact congrArg Sum.inr e₁

private theorem Sched.packable (h : Sched k rows c τ) (hs : 0 < span k rows.length) :
    Packable k rows := by
  have hsum := (h.clock_eq hs).2
  set L := span k rows.length with hL
  let S := (Finset.range (3 * k)).filter fun j => τ j (3 * rows.length - 1) + 1 ≤ L
  -- at least `k` jobs end no later than the clock
  have hS : k ≤ S.card := by
    by_contra hlt
    let S' := (Finset.range (3 * k)).filter fun j => ¬ τ j (3 * rows.length - 1) + 1 ≤ L
    have h₁ : S.card + S'.card = 3 * k :=
      (Finset.card_filter_add_card_filter_not _).trans (Finset.card_range _)
    have h₂ : S'.card * (L + 1) ≤ slack k rows.length := by
      rw [← smul_eq_mul]
      refine (Finset.card_nsmul_le_sum S' _ _ fun j hj => ?_).trans
        ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsum)
      have := (Finset.mem_filter.1 hj).2
      omega
    have h₃ := Nat.mul_le_mul_right (L + 1) (show 2 * k + 1 ≤ S'.card by omega)
    rw [slack, ← hL] at h₂
    rw [Nat.add_mul, Nat.mul_add] at h₃
    unfold span at hL
    omega
  obtain ⟨S', hS', hcard⟩ := Finset.exists_subset_card_eq hS
  refine ⟨S', hS'.trans (Finset.filter_subset _ _), hcard, fun r hr => ?_⟩
  have := h.share hs (S := S') (fun j hj => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 (hS' hj)
    exact ⟨Finset.mem_range.1 h₁, h₂⟩) hr
  omega

end Soundness

-- The packed items fill the turns of the clock, and the other jobs follow it one by one.
private theorem sched_of_packable {k : ℕ} {rows : List Row} (hk : 0 < k) (hr : 0 < rows.length)
    (hp : Packable k rows) : ∃ c τ, Sched k rows c τ := by
  obtain ⟨S, hS, hcard, hrow⟩ := hp
  obtain ⟨rank, rank_lt, rank_inj⟩ : ∃ rank : ℕ → ℕ, (∀ j ∈ S, rank j < k) ∧
      ∀ i ∈ S, ∀ j ∈ S, rank i = rank j → i = j := by
    let e := S.equivFinOfCardEq hcard
    refine ⟨fun j => if h : j ∈ S then e ⟨j, h⟩ else 0, fun j hj => ?_, fun i hi j hj h => ?_⟩
    · simp [hj]
    · simpa [hi, hj, Fin.val_inj] using h
  let slot (j p : ℕ) : ℕ := if p % 3 = 0 then rank j else if p % 3 = 2 then k + rank j
    else if proc rows j p = 1 then k else rank j
  let τ (j p : ℕ) : ℕ := if j ∈ S then turn rows j p * (2 * k) + slot j p
    else span k rows.length + j * (3 * rows.length) + p
  have slot_cases (j p : ℕ) : p % 3 = 0 ∧ proc rows j p = 1 ∧ slot j p = rank j ∨
      p % 3 = 2 ∧ proc rows j p = 2 ∧ slot j p = k + rank j ∨
      p % 3 = 1 ∧ proc rows j p = 1 ∧ slot j p = k ∧
        meets j (rows.getD (p / 3) (0, 0, 0)) = true ∨
      p % 3 = 1 ∧ proc rows j p = 2 ∧ slot j p = rank j := by
    rcases proc_cases rows j p with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, ⟨h', hm⟩ | h'⟩
    · simp [slot, h, h']
    · simp [slot, h, h']
    · simp only [slot, h, h', hm]
      simp
    · simp [slot, h, h']
  have slot_lt {j : ℕ} (hj : j ∈ S) (p : ℕ) : slot j p < 2 * k := by
    have := slot_cases j p
    have := rank_lt j hj
    omega
  have τ_in {j : ℕ} (hj : j ∈ S) (p : ℕ) : τ j p = turn rows j p * (2 * k) + slot j p := by
    simp [τ, hj]
  have τ_out {j : ℕ} (hj : j ∉ S) (p : ℕ) :
      τ j p = span k rows.length + j * (3 * rows.length) + p := by
    simp [τ, hj]
  have τ_div {j : ℕ} (hj : j ∈ S) (p : ℕ) :
      τ j p / (2 * k) = turn rows j p ∧ τ j p % (2 * k) = slot j p := by
    rw [τ_in hj, Nat.div_mod_unique (by omega)]
    exact ⟨by rw [Nat.mul_comm, Nat.add_comm], slot_lt hj p⟩
  have τ_lt {j p : ℕ} (hj : j ∈ S) (hp : p < 3 * rows.length) :
      τ j p < 4 * k * rows.length := by
    have h₁ := Nat.mul_le_mul_right (2 * k) (show turn rows j p + 1 ≤ 2 * rows.length by
      have := proc_cases rows j p
      unfold turn
      omega)
    have h₂ := slot_lt hj p
    rw [Nat.add_mul, show 2 * rows.length * (2 * k) = 4 * k * rows.length by ring] at h₁
    rw [τ_in hj]
    omega
  have inc (j p : ℕ) : τ j p < τ j (p + 1) := by
    by_cases hj : j ∈ S
    · have h₁ := rank_lt j hj
      have h₂ := slot_lt hj p
      rw [τ_in hj, τ_in hj]
      have ht : turn rows j (p + 1) = turn rows j p + 1 ∨
          turn rows j (p + 1) = turn rows j p ∧ slot j p < slot j (p + 1) := by
        have := slot_cases j p
        have := slot_cases j (p + 1)
        unfold turn
        omega
      rcases ht with h | ⟨h, h'⟩ <;> rw [h]
      · rw [Nat.add_mul]
        omega
      · omega
    · rw [τ_out hj, τ_out hj]
      omega
  refine ⟨fun t => t, τ, fun t _ => Nat.lt_succ_self t, fun j _ p _ => inc j p, ?_, ?_, ?_⟩
  · intro t ht j _ p hp (he : t = τ j p)
    by_cases hj : j ∈ S
    · have h₁ := slot_cases j p
      have h₂ := rank_lt j hj
      rw [notMem_tick (by omega), he, (τ_div hj p).1, (τ_div hj p).2]
      refine ⟨τ_lt hj hp, ?_, fun _ => by omega⟩
      unfold turn
      omega
    · rw [τ_out hj] at he
      omega
  · intro j _ p hp j' _ p' hp' he hmm
    by_cases hj : j ∈ S <;> by_cases hj' : j' ∈ S
    · have ht : turn rows j p = turn rows j' p' := by rw [← (τ_div hj p).1, ← (τ_div hj' p').1, he]
      have hs : slot j p = slot j' p' := by rw [← (τ_div hj p).2, ← (τ_div hj' p').2, he]
      have h₁ := slot_cases j p
      have h₂ := slot_cases j' p'
      have h₃ := rank_lt j hj
      have h₄ := rank_lt j' hj'
      have h₅ : p / 3 = p' / 3 := by unfold turn at ht; omega
      suffices j = j' by subst this; exact ⟨rfl, eq_of_lt (fun p _ => inc j p) hp hp' he⟩
      by_cases h : rank j = rank j'
      · exact rank_inj j hj j' hj' h
      · have hi : p / 3 < rows.length := by omega
        have hj₂ : meets j (rows.getD (p / 3) (0, 0, 0)) = true := by
          rcases h₁ with h₁ | h₁ | h₁ | h₁ <;> first | exact h₁.2.2.2 | (exfalso; omega)
        have hj₃ : meets j' (rows.getD (p' / 3) (0, 0, 0)) = true := by
          rcases h₂ with h₂ | h₂ | h₂ | h₂ <;> first | exact h₂.2.2.2 | (exfalso; omega)
        rw [List.getD_eq_getElem _ _ hi] at hj₂
        rw [← h₅, List.getD_eq_getElem _ _ hi] at hj₃
        exact Finset.card_le_one.1 (hrow _ (List.getElem_mem hi)) _
          (Finset.mem_filter.2 ⟨hj, hj₂⟩) _ (Finset.mem_filter.2 ⟨hj', hj₃⟩)
    · have := τ_lt hj hp
      rw [he, τ_out hj', span] at this
      omega
    · have := τ_lt hj' hp'
      rw [← he, τ_out hj, span] at this
      omega
    · rw [τ_out hj, τ_out hj', Nat.add_assoc, Nat.add_assoc, Nat.add_left_cancel_iff,
        Nat.mul_comm j, Nat.mul_comm j'] at he
      have h₁ := congrArg (· / (3 * rows.length)) he
      have h₂ := congrArg (· % (3 * rows.length)) he
      simp only [Nat.mul_add_div (by omega : 0 < 3 * rows.length), Nat.mul_add_mod,
        Nat.div_eq_of_lt hp, Nat.div_eq_of_lt hp', Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hp',
        Nat.add_zero] at h₁ h₂
      exact ⟨h₁, h₂⟩
  · have hin : ∑ j ∈ S, (τ j (3 * rows.length - 1) + 1) ≤ k * (4 * k * rows.length) := by
      have h := Finset.sum_le_card_nsmul S (fun j => τ j (3 * rows.length - 1) + 1) _
        fun j hj => τ_lt hj (by omega)
      rwa [smul_eq_mul, hcard] at h
    have hout : ∑ j ∈ Finset.range (3 * k) \ S, (τ j (3 * rows.length - 1) + 1) ≤
        2 * k * (span k rows.length + 3 * k * (3 * rows.length)) := by
      have hc : (Finset.range (3 * k) \ S).card = 2 * k := by
        rw [Finset.card_sdiff_of_subset hS, Finset.card_range, hcard]
        omega
      have h := Finset.sum_le_card_nsmul (Finset.range (3 * k) \ S)
        (fun j => τ j (3 * rows.length - 1) + 1) (span k rows.length + 3 * k * (3 * rows.length))
        fun j hj => by
          obtain ⟨hj₁, hj₂⟩ := Finset.mem_sdiff.1 hj
          have h := Nat.mul_le_mul_right (3 * rows.length)
            (show j + 1 ≤ 3 * k from Finset.mem_range.1 hj₁)
          rw [Nat.add_mul] at h
          rw [τ_out hj₂]
          omega
      rwa [smul_eq_mul, hc] at h
    have hs : 0 < span k rows.length := by unfold span; positivity
    have hZ : k * (4 * k * rows.length) + 2 * k * (3 * k * (3 * rows.length)) =
      22 * k * k * rows.length := by ring
    rw [← Finset.sum_sdiff hS, Nat.sub_add_cancel hs, slack]
    rw [Nat.mul_add] at hout
    omega

/-! ### Schedules of the shop -/

private theorem shop_wellFormed {k : ℕ} {rows : List Row} (hs : 0 < span k rows.length)
    (hr : 0 < rows.length) : WellFormed (shop k rows) := by
  have hjobs : ∀ job ∈ (shop k rows).1.2.1, job ≠ [] ∧
      ∀ μ ∈ job, μ = [1] ∨ μ = [2] ∨ μ = [1, 2] := by
    intro job hj
    rcases List.mem_cons.1 hj with rfl | hj
    · refine ⟨by simp [hs.ne'], fun μ hμ => ?_⟩
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hμ
      unfold tick
      split_ifs <;> simp
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hj
      refine ⟨List.ne_nil_of_length_pos (by rw [(chain_spec rows j).1]; omega), fun μ hμ => ?_⟩
      obtain ⟨r, -, hμ⟩ := List.mem_flatMap.1 hμ
      split at hμ <;> simp at hμ <;> tauto
  refine ⟨⟨rfl, fun job hj => (hjobs job hj).1, fun job hj μ hμ => ?_,
    fun job hj μ hμ i hi => ?_⟩, by simp [shop]⟩
  · rcases (hjobs job hj).2 μ hμ with rfl | rfl | rfl <;> simp
  · change 1 ≤ i ∧ i ≤ 2
    rcases (hjobs job hj).2 μ hμ with rfl | rfl | rfl <;> simp at hi <;> omega

-- Feasibility in terms of start times by job number and position.
private theorem feasible_iff_times {m K : ℕ} {L : List (List (List ℕ))} {w : List (ℕ × ℕ)}
    (hne : ∀ l ∈ L, l ≠ []) :
    UnitMultiprocessorTaskJobShopReleaseWeightedFeasible ((m, L, K), w) ↔
      ∃ θ : ℕ → ℕ → ℕ,
        (∀ j p, p + 1 < (L.getD j []).length → θ j p < θ j (p + 1)) ∧
        (∀ j p j' p', p < (L.getD j []).length → p' < (L.getD j' []).length → θ j p = θ j' p' →
          ∀ M ∈ (L.getD j []).getD p [], M ∈ (L.getD j' []).getD p' [] → j = j' ∧ p = p') ∧
        (∀ j < L.length, (w.getD j (0, 0)).1 ≤ θ j 0) ∧
        ∑ j ∈ Finset.range L.length,
          (w.getD j (0, 0)).2 * (θ j ((L.getD j []).length - 1) + 1) ≤ K := by
  have get (j : Fin L.length) : L.getD j [] = L.get j := List.getD_eq_getElem _ _ j.isLt
  have task (j : Fin L.length) (p : Fin (L.get j).length) :
      (L.getD j []).getD p [] = (L.get j).get p := by
    rw [get, List.getD_eq_getElem _ _ p.isLt]
    rfl
  have pos (j : Fin L.length) : 0 < (L.get j).length :=
    List.length_pos_iff.2 (hne _ (List.get_mem L j))
  have lift {j p : ℕ} (h : p < (L.getD j []).length) :
      ∃ (j' : Fin L.length) (p' : Fin (L.get j').length), j'.1 = j ∧ p'.1 = p := by
    by_cases hj : j < L.length
    · exact ⟨⟨j, hj⟩, ⟨p, by rwa [← get]⟩, rfl, rfl⟩
    · rw [List.getD_eq_default _ _ (not_lt.1 hj)] at h
      exact absurd h (Nat.not_lt_zero p)
  constructor
  · rintro ⟨σ, ⟨h₁, h₂⟩, hrel, C, hC, hsum⟩
    let θ (j p : ℕ) : ℕ :=
      if h : ∃ hj : j < L.length, p < (L.get ⟨j, hj⟩).length then σ ⟨⟨j, h.1⟩, ⟨p, h.2⟩⟩ else 0
    have hθ (j : Fin L.length) (p : Fin (L.get j).length) : θ j p = σ ⟨j, p⟩ :=
      dite_eq_left ⟨j.isLt, p.isLt⟩
    refine ⟨θ, fun j p hp => ?_, fun j p j' p' hp hp' he M hM hM' => ?_, fun j hj => ?_, ?_⟩
    · obtain ⟨j, p', rfl, hp'⟩ := lift hp
      have h := h₂ j ⟨p, show p < (L.get j).length by omega⟩ p' hp'
      rw [← hθ, ← hθ, hp'] at h
      exact h
    · obtain ⟨j, p, rfl, rfl⟩ := lift hp
      obtain ⟨j', p', rfl, rfl⟩ := lift hp'
      rw [task] at hM hM'
      rw [hθ, hθ] at he
      by_contra hne'
      refine h₁ ⟨j, p⟩ ⟨j', p'⟩ (fun h => hne' ?_) ⟨M, hM, hM'⟩ he
      cases h
      exact ⟨rfl, rfl⟩
    · have h := hrel ⟨j, hj⟩ ⟨0, pos _⟩ rfl
      rwa [← hθ] at h
    · rw [Finset.sum_range]
      refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) hsum
      have hp := pos j
      have h := hC j ⟨(L.get j).length - 1, Nat.sub_one_lt hp.ne'⟩ (Nat.sub_add_cancel hp)
      rw [← hθ] at h
      rw [get]
      exact congrArg _ h.symm
  · rintro ⟨θ, h₁, h₂, hrel, hsum⟩
    refine ⟨fun t => θ t.1 t.2, ⟨fun t t' hne' hM he => hne' ?_, fun j p p' hp => ?_⟩,
      fun j p hp => ?_, fun j => θ j ((L.getD j []).length - 1) + 1, fun j p hp => ?_, ?_⟩
    · obtain ⟨j, p⟩ := t
      obtain ⟨j', p'⟩ := t'
      obtain ⟨M, hM, hM'⟩ := hM
      obtain ⟨hj, hp⟩ := h₂ j p j' p' (by rw [get]; exact p.isLt) (by rw [get]; exact p'.isLt) he M
        (by rw [task]; exact hM) (by rw [task]; exact hM')
      obtain rfl := Fin.ext hj
      obtain rfl := Fin.ext hp
      rfl
    · have := h₁ j p (by rw [get, ← hp]; exact p'.isLt)
      dsimp only
      rw [hp]
      exact this
    · dsimp only
      rw [hp]
      exact hrel j j.isLt
    · dsimp only
      rw [get, show p.1 = (L.get j).length - 1 by have : p.1 + 1 = (L.get j).length := hp; omega]
    · rw [Finset.sum_range] at hsum
      exact hsum

private theorem shop_feasible_iff {k : ℕ} {rows : List Row} (hs : 0 < span k rows.length)
    (hr : 0 < rows.length) : UnitMultiprocessorTaskJobShopReleaseWeightedFeasible (shop k rows) ↔
      ∃ c τ, Sched k rows c τ := by
  let L := (List.range (span k rows.length)).map (tick k rows.length) ::
    (List.range (3 * k)).map (chain rows)
  let w := (0, slack k rows.length + 1) :: (List.range (3 * k)).map fun _ => (0, 1)
  have hL : L.length = 3 * k + 1 := by simp [L]
  have hc : (L.getD 0 []).length = span k rows.length := by simp [L]
  have hc' {t : ℕ} (ht : t < span k rows.length) :
      (L.getD 0 []).getD t [] = tick k rows.length t := by simp [L, ht]
  have hj {j : ℕ} (h : j < 3 * k) : L.getD (j + 1) [] = chain rows j := by simp [L, h]
  have valid {j p : ℕ} : p < (L.getD (j + 1) []).length ↔ j < 3 * k ∧ p < 3 * rows.length := by
    by_cases h : j < 3 * k
    · rw [hj h, (chain_spec rows j).1, and_iff_right h]
    · rw [List.getD_eq_default _ _ (by omega)]
      simp [h]
  have task {j p M : ℕ} (h : j < 3 * k ∧ p < 3 * rows.length) :
      M ∈ (L.getD (j + 1) []).getD p [] ↔ M = proc rows j p := by
    rw [hj h.1, (chain_spec rows j).2 p h.2, List.mem_singleton]
  have hw {j : ℕ} (h : j < 3 * k) : w.getD (j + 1) (0, 0) = (0, 1) := by simp [w, h]
  have hsum (θ : ℕ → ℕ → ℕ) : ∑ j ∈ Finset.range L.length,
      (w.getD j (0, 0)).2 * (θ j ((L.getD j []).length - 1) + 1) =
        (slack k rows.length + 1) * (θ 0 (span k rows.length - 1) + 1) +
          ∑ j ∈ Finset.range (3 * k), (θ (j + 1) (3 * rows.length - 1) + 1) := by
    rw [hL, Finset.sum_range_succ', Nat.add_comm, hc]
    refine congrArg _ (Finset.sum_congr rfl fun j h => ?_)
    rw [hj (Finset.mem_range.1 h), hw (Finset.mem_range.1 h), (chain_spec rows j).1, Nat.one_mul]
  have hne : ∀ l ∈ L, l ≠ [] := (shop_wellFormed hs hr).1.2.1
  refine (feasible_iff_times (w := w) hne).trans ⟨?_, ?_⟩
  · rintro ⟨θ, h₁, h₂, -, h₃⟩
    exact ⟨θ 0, fun j => θ (j + 1), {
      clock_lt := fun t ht => h₁ 0 t (ht.trans_eq hc.symm)
      job_lt := fun j hj p hp => h₁ (j + 1) p (valid.2 ⟨hj, hp⟩)
      clock_free := fun t ht j hj p hp he hM => Nat.succ_ne_zero j
        (h₂ 0 t (j + 1) p (ht.trans_eq hc.symm) (valid.2 ⟨hj, hp⟩) he _ (by rwa [hc' ht])
          ((task ⟨hj, hp⟩).2 rfl)).1.symm
      job_free := fun j hj p hp j' hj' p' hp' he hM => by
        simpa using h₂ (j + 1) p (j' + 1) p' (valid.2 ⟨hj, hp⟩) (valid.2 ⟨hj', hp'⟩) he _
          ((task ⟨hj, hp⟩).2 rfl) ((task ⟨hj', hp'⟩).2 hM)
      cost := (hsum θ).ge.trans h₃ }⟩
  · rintro ⟨c, τ, h⟩
    refine ⟨fun j => Nat.casesOn j c τ, ?_, ?_, ?_, (hsum _).trans_le h.cost⟩
    · rintro (_ | j) p hp
      · exact h.clock_lt p (hp.trans_eq hc)
      · exact h.job_lt j (valid.1 hp).1 p (valid.1 hp).2
    · rintro (_ | j) p (_ | j') p' hp hp' he M hM hM'
      · exact ⟨rfl, eq_of_lt h.clock_lt (hp.trans_eq hc) (hp'.trans_eq hc) he⟩
      · have hq := valid.1 hp'
        rw [hc' (hp.trans_eq hc), (task hq).1 hM'] at hM
        exact absurd hM (h.clock_free p (hp.trans_eq hc) j' hq.1 p' hq.2 he)
      · have hq := valid.1 hp
        rw [hc' (hp'.trans_eq hc), (task hq).1 hM] at hM'
        exact absurd hM' (h.clock_free p' (hp'.trans_eq hc) j hq.1 p hq.2 he.symm)
      · have hq := valid.1 hp
        have hq' := valid.1 hp'
        obtain ⟨rfl, e⟩ := h.job_free j hq.1 p hq.2 j' hq'.1 p' hq'.2 he
          (((task hq).1 hM).symm.trans ((task hq').1 hM'))
        exact ⟨rfl, e⟩
    · rintro (_ | j) h
      · exact Nat.zero_le _
      · rw [hw (by omega)]
        exact Nat.zero_le _

/-! ### Polynomial time -/

private theorem polyColorRows : PolyRaw fun p : List Bool × List (ℕ × ℕ) =>
    colorRows p.1.length p.2 := by
  have h₁ : PolyRaw fun v : ℕ => 3 * v := natMul (const 3) PolyRaw.id
  have h₂ : PolyRaw fun q : (ℕ × ℕ) × ℕ => 3 * q.1.1 + q.2 := natAdd (fst.comp (fst.comp h₁)) snd
  have h₃ : PolyRaw fun q : (ℕ × ℕ) × ℕ => 3 * q.1.2 + q.2 := natAdd (fst.comp (snd.comp h₁)) snd
  have h₄ : PolyRaw fun e : ℕ × ℕ => (List.range 3).map fun t =>
      (3 * e.1 + t, 3 * e.2 + t, 3 * e.2 + t) :=
    PolyRaw.listMap (const (List.range 3)) (pair h₂ (pair h₃ h₃))
  exact PolyRaw.append
    (PolyRaw.listMap (f := fun _ v => (3 * v, 3 * v + 1, 3 * v + 2)) (fst.comp rangeLength)
      (snd.comp (pair h₁ (pair (natAdd h₁ (const 1)) (natAdd h₁ (const 2))))))
    (PolyRaw.listFlatMap (f := fun _ (e : ℕ × ℕ) => (List.range 3).map fun t =>
      (3 * e.1 + t, 3 * e.2 + t, 3 * e.2 + t)) snd (snd.comp h₄))

private theorem polyChain : PolyRaw fun p : List Row × ℕ => chain p.1 p.2 := by
  have eq {f : (List Row × ℕ) × Row → ℕ} (hf : PolyRaw f) :
      PolyRaw fun q : (List Row × ℕ) × Row => decide (q.1.2 = f q) :=
    (pair (fst.comp snd) hf).comp natEq
  exact PolyRaw.listFlatMap (f := fun p r => [[1], if meets p.2 r then [1] else [2], [2]]) fst
    ((const [1]).cons ((PolyRaw.ite (PolyRaw.boolOp or (eq (snd.comp fst))
      (PolyRaw.boolOp or (eq (snd.comp snd_fst)) (eq (snd.comp snd_snd))))
        (const [1]) (const [2])).cons (const [[2]])))

private theorem polyTick : PolyRaw fun p : (ℕ × ℕ) × ℕ => tick p.1.1 p.1.2 p.2 := by
  have mod {f g : (ℕ × ℕ) × ℕ → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw fun p => f p % g p := (pair hf hg).comp BinaryNatArith.natMod_raw
  have hk : PolyRaw fun p : (ℕ × ℕ) × ℕ => 2 * p.1.1 := natMul (const 2) (fst.comp fst)
  have h₁ := (pair snd (natMul (natMul (const 4) (fst.comp fst)) (fst.comp snd))).comp natLt
  have h₂ := (pair (mod (natDiv snd hk) (const 2)) (const 1)).comp natEq
  have h₃ := (pair (mod snd hk) (natAdd (fst.comp fst) (const 1))).comp natLt
  exact .ite (.boolOp and h₁ h₂) (const [1]) (.ite (.boolOp and h₁ h₃) (const [2]) (const [1, 2]))

section Count

variable {α : Type} [BitstringEncoding α] {f g : α → ℕ}

-- The numbers that a polynomial-time program can count up to.
private def Count (f : α → ℕ) : Prop := PolyRaw fun a => List.range (f a)

private theorem Count.add (hf : Count f) (hg : Count g) : Count fun a => f a + g a :=
  ((hf.append hg).comp rangeLength).congr fun a => by simp

private theorem Count.mul (hf : Count f) (hg : Count g) : Count fun a => f a * g a :=
  ((PolyRaw.listFlatMap (f := fun a _ => List.range (g a)) hf (fst.comp hg)).comp
    rangeLength).congr fun a => by simp

private theorem Count.nat (hf : Count f) : PolyRaw f :=
  (hf.comp PolyRaw.length).congr fun a => by simp

end Count

private theorem polyShop : PolyRaw fun p : List Bool × List Row => shop p.1.length p.2 := by
  have hk : Count fun p : List Bool × List Row => p.1.length := fst.comp rangeLength
  have hm : Count fun p : List Bool × List Row => p.2.length := snd.comp rangeLength
  have hc (c : ℕ) : Count fun _ : List Bool × List Row => c := const _
  have hZ := (((hc 22).mul hk).mul hk).mul hm
  have hL := (((hc 4).mul hk).mul hm).add hZ
  have hT := natAdd (natMul (natMul (const 2) hk.nat) hL.nat) hZ.nat
  have hw := natAdd hT (const 1)
  exact pair (pair (const 2) (pair
      ((PolyRaw.listMap hL ((pair (fst.comp (pair hk.nat hm.nat)) snd).comp polyTick)).cons
        (PolyRaw.listMap ((hc 3).mul hk) ((pair (fst.comp snd) snd).comp polyChain)))
      (natAdd (natMul hw hL.nat) hT)))
    ((pair (const 0) hw).cons (PolyRaw.listMap (f := fun _ _ => (0, 1)) ((hc 3).mul hk) (const _)))

/-! ### The reduction from SAT -/

private theorem shop_correct {k : ℕ} {es : List (ℕ × ℕ)} (hk : 0 < k)
    (hb : ∀ e ∈ es, e.1 < k ∧ e.2 < k ∧ e.1 ≠ e.2) :
    unitMultiprocessorTaskJobShopReleaseWeightedDec (bitEncode (shop k (colorRows k es))) = true ↔
      ∃ c, ColProper c es := by
  have hr : 0 < (colorRows k es).length := by
    rw [colorRows, List.length_append, List.length_map, List.length_range]
    omega
  have hs : 0 < span k (colorRows k es).length := by unfold span; positivity
  simp only [unitMultiprocessorTaskJobShopReleaseWeightedDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  rw [and_iff_right (shop_wellFormed hs hr), shop_feasible_iff hs hr, ← packable_colorRows hb]
  exact ⟨fun ⟨_, _, h⟩ => h.packable hs, sched_of_packable hk hr⟩

/-- **SAT reduces to MULTIPROCESSOR-TASK JOB SHOP `JMPT2|r_i;p_ij=1|Σw_iC_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (1998); Brucker and Knust, scheduling
classification, class `mpt_shop`; Brucker (2007), Chapter 11. -/
public theorem satDec_polyManyOneRed_unitMultiprocessorTaskJobShopReleaseWeighted :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitMultiprocessorTaskJobShopReleaseWeightedDec := by
  obtain ⟨F, hF, henc⟩ := (pair fst ((pair fst (snd.comp snd_fst)).comp polyColorRows)).comp
    (f := fun a : List Bool × GraphColoringInstance => _) polyShop
  refine ⟨fun x => F (delimit (bitEncode (reduceCol x)) ++ convF (reduceCol x)),
    (FrameLoop.polyPack (isPolyTime_reduceCol.comp polyEncode)
      (isPolyTime_reduceCol.comp isPolyTime_convF)).comp hF, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range x
  have hn : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hb' : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨((wellFormed_target hn).2 e he).1, ((wellFormed_target hn).2 e he).2.1,
      ((wellFormed_target hn).2 e he).2.2.1⟩
  -- the string writes `n` and the ends of every edge in unary, so it is long enough
  have hlen : n + 3 * es.length < (encodeE n es).length := by
    have h := List.length_nsmul_le_sum (es.map fun e => e.1 + (e.2 + 1 + 1)) 3 fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      have := (hb e he).2.2
      omega
    simp only [encodeE, List.length_append, List.length_replicate, List.length_cons,
      List.length_flatMap, List.length_nil, List.length_map, smul_eq_mul, Nat.zero_add] at h ⊢
    omega
  beta_reduce
  rw [satDec_eq_col3Dec_reduceCol, hx, convF_encodeE, ← PolyRaw.encode_pair, henc,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hn, ← colorable_target_iff hb]
  exact (colorable_iff_exists_colProper hb').trans (shop_correct (by omega) fun e he =>
    ⟨(hb' e he).1.trans hlen, (hb' e he).2.1.trans hlen, (hb' e he).2.2⟩).symm

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeighted
