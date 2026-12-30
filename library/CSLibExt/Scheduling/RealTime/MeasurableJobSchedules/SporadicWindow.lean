/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
public import CSLibExt.Scheduling.RealTime.PeriodicTasks
public import CSLibExt.Scheduling.RealTime.MeasurableJobSchedules
public import Mathlib.Basic.ENNReal.Operations

/-!
# Sporadic tasks: jobs released and due in a window

The count treats release and deadline as separate endpoints; it does not count carry-in or
predict service on any particular processor. Periodic full-work streams attain the bound.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Cslib.Scheduling.RealTime.SporadicTasks

open MeasureTheory Set
open scoped NNReal ENNReal

/-- **Parameters of a sporadic task.**
The worst-case execution requirement is nonnegative, and the minimum inter-arrival time and
relative deadline are strictly positive. No ordering between the latter two is imposed.

Source: Davis and Burns, [§2.2](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
structure Task where
  /-- **Worst-case execution requirement.**
The work of each job is bounded by this nonnegative value.

Source: Davis and Burns, [§2.2](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
  C : ℝ≥0
  /-- **Minimum separation between releases.**
Consecutive releases of the same task are separated by at least this much time.

Source: Davis and Burns, [§2.2](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
  T : ℝ≥0
  /-- **Relative deadline.**
Each job is due this much time after its release.

Source: Davis and Burns, [§2.2](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
  D : ℝ≥0
  hT : 0 < T
  hD : 0 < D

/-- **Implicit relative deadline.**
The relative deadline equals the minimum inter-arrival time.

Source: Davis and Burns, [§2.2](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=5),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
def ImplicitDeadline (τ : Task) : Prop := τ.D = τ.T

/-- **Admissible family of sporadic jobs.**
At each task, consecutive releases are separated by at least `T`, work is at most `C`, and
the absolute deadline is the release plus `D`.

Source: Davis and Burns, [§2.2](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
def Admissible {n : ℕ} (tasks : Fin n → Task) (jobs : Fin n → ℕ → Job) : Prop :=
  ∀ i k, (jobs i k).release + (tasks i).T ≤ (jobs i (k + 1)).release ∧
    (jobs i k).work ≤ (tasks i).C ∧
    (jobs i k).deadline = (jobs i k).release + (tasks i).D

/-- **Periodic family of sporadic jobs.**
The family is admissible and consecutive releases of each task are exactly one period apart.

Source: Davis and Burns, [§2.2](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
def Periodic {n : ℕ} (tasks : Fin n → Task) (jobs : Fin n → ℕ → Job) : Prop :=
  Admissible tasks jobs ∧
    ∀ i k, (jobs i (k + 1)).release = (jobs i k).release + (tasks i).T

/-- **Embedding of a periodic task with implicit deadline.**
Keep the execution requirement and period and take the relative deadline to equal the period.
The release phase is accounted for by the job stream, not the parameter triple.

Source: Davis and Burns, [§2.2](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
def ofPeriodicTask (τ : PeriodicTask) : Task where
  C := τ.C
  T := τ.T
  D := τ.T
  hT := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one τ.hT
  hD := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one τ.hT

/-- **Jobs from an implicit-deadline periodic task set.**
Use the periodic model’s phased releases and deadlines, with work equal to the task’s full
execution requirement.

Source: Davis and Burns, [§2.2](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
def periodicJobs {n : ℕ} (tasks : TaskSet (Fin n)) (i : Fin n) (k : ℕ) : Job where
  release := release tasks i k
  work := (tasks i).C
  deadline := deadline tasks i k
  release_le_deadline := by
    exact_mod_cast (show release tasks i k ≤ deadline tasks i k from by
      simp [release, deadline, Nat.succ_mul])

/-- **Execution of a one-processor sporadic job stream.**
At each real instant the processor is idle or assigned to one released job. Measurability is
imposed here so that elapsed service can be measured.

Source: Davis and Burns, [§§2.2–2.3](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
structure Execution {n : ℕ} (jobs : Fin n → ℕ → Job) where
  /-- **Assignment of the processor.**
At any instant the assignment specifies one task and job index, or idle.

Source: Davis and Burns, [§§2.2–2.3](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
  assign : ℝ → Option (Fin n × ℕ)
  measurable_assign : @NullMeasurable ℝ (Option (Fin n × ℕ)) _ ⊤ assign volume
  released : ∀ t i k, assign t = some (i, k) → ((jobs i k).release : ℝ) ≤ t

/-- **Service received by a job before a time.**
Measure the instants in the half-open interval from zero to `t` at which the processor is
assigned to that job. This model uses real Lebesgue measure.

Source: Davis and Burns, [§2.2](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
def service {n : ℕ} {jobs : Fin n → ℕ → Job} (σ : Execution jobs)
    (i : Fin n) (k : ℕ) (t : ℝ≥0) : ℝ :=
  volume.real (Ico 0 (t : ℝ) ∩ σ.assign ⁻¹' {some (i, k)})

/-- **Active sporadic job.**
The job has been released and its accumulated service is still below its requested work.

Source: Davis and Burns, [§§2.2–2.3](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
def Active {n : ℕ} {jobs : Fin n → ℕ → Job} (σ : Execution jobs)
    (i : Fin n) (k : ℕ) (t : ℝ≥0) : Prop :=
  (jobs i k).release ≤ t ∧ service σ i k t < (jobs i k).work

/-- **Work-conserving fixed task priorities on one processor.**
Priorities are static by task and distinct; at nonnegative times the processor is idle exactly
when no job is active and otherwise runs an active job of minimal priority number.

Source: Davis and Burns, [§2.3](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=5),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
def FixedPriority {n : ℕ} {jobs : Fin n → ℕ → Job}
    (rule : PriorityRule (Fin n) ℕ) (σ : Execution jobs) : Prop :=
  IsFixedPriority (Fin n) ℕ rule ∧
    Function.Injective (fun i => rule i 0) ∧
    ∀ t : ℝ≥0,
      (σ.assign t = none ↔ ¬ ∃ i k, Active σ i k t) ∧
      (∀ i k, σ.assign t = some (i, k) →
        Active σ i k t ∧ ∀ j l, Active σ j l t → rule i k ≤ rule j l)

/-- **Response time of a job in an execution.**
Take the infimum of elapsed times from release at which service has reached the job’s work.
The value is infinite if there is no such time.

Source: Davis and Burns, [§2.2](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
def jobResponseTime {n : ℕ} {jobs : Fin n → ℕ → Job} (σ : Execution jobs)
    (i : Fin n) (k : ℕ) : ℝ≥0∞ :=
  sInf {r | ∃ t : ℝ≥0, (jobs i k).release ≤ t ∧
    (jobs i k).work ≤ service σ i k t ∧
    r = ENNReal.ofReal ((t : ℝ) - (jobs i k).release)}

/-- **Worst-case response time of a sporadic task.**
Take the supremum over the task’s jobs, admissible release and work sequences, and executions
consistent with the fixed-priority rule. An empty family has supremum zero in the extended
nonnegative reals; no existence theorem for such executions is asserted.

Source: Davis and Burns, [§2.2](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
def worstCaseResponseTime {n : ℕ} (tasks : Fin n → Task)
    (rule : PriorityRule (Fin n) ℕ) (i : Fin n) : ℝ≥0∞ :=
  sSup {r | ∃ jobs : Fin n → ℕ → Job, Admissible tasks jobs ∧
    ∃ σ : Execution jobs, FixedPriority rule σ ∧ ∃ k, r = jobResponseTime σ i k}

/-- **Meeting deadlines under a fixed-priority rule.**
Priorities are fixed by task and distinct; each task’s worst-case response time is at most
its relative deadline.

Source: Davis and Burns, [§2.4, PDF p. 6](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=6),
for schedulability in terms of worst-case response time under a given scheduling algorithm. -/
def Schedulable {n : ℕ} (tasks : Fin n → Task)
    (rule : PriorityRule (Fin n) ℕ) : Prop :=
  IsFixedPriority (Fin n) ℕ rule ∧ Function.Injective (fun i => rule i 0) ∧
    ∀ i, worstCaseResponseTime tasks rule i ≤ (tasks i).D

/-- **Deadline-monotonic assignment of task priorities.**
Distinct static priorities put each task with a strictly shorter relative deadline ahead of
a task with a longer one. This is a definition, not an optimality theorem.

Source: Davis and Burns, [§5](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=13),
for the scheduling model; the representation here uses nonnegative real job parameters. -/
def DeadlineMonotonic {n : ℕ} (tasks : Fin n → Task)
    (rule : PriorityRule (Fin n) ℕ) : Prop :=
  IsFixedPriority (Fin n) ℕ rule ∧ Function.Injective (fun i => rule i 0) ∧
    ∀ i j, (tasks i).D < (tasks j).D → rule i 0 < rule j 0

/-- **Task parameter triples with constrained deadlines.** Let $C$ be a nonnegative execution-time
bound, $T$ a positive minimum inter-arrival time, and $D$ a positive relative deadline, all real.
A task with these parameters belongs to the set exactly when $D \le T$.

Source: R. I. Davis and A. Burns, “A survey of hard real-time scheduling for multiprocessor
systems”, §2.2, https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf. -/
public def constrainedDeadlineSporadicTasks :
  { S : Set Task // ∀ τ, τ ∈ S ↔ τ.D ≤ τ.T } :=
  ⟨{τ | τ.D ≤ τ.T}, fun _ => Iff.rfl⟩

/-- **Phased periodic jobs embed with implicit deadlines.** The releases and deadlines of
an integer-slot periodic task family give an admissible periodic stream of the corresponding
real-valued tasks, each with relative deadline equal to its period. Phases need not agree.

Source: Davis and Burns, [§2.2, PDF pp. 4–5](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for periodic releases and implicit deadlines; the embedding of the discrete model is proved here. -/
theorem periodicJobs_periodic {n : ℕ} (ts : TaskSet (Fin n)) :
    Periodic (fun i => ofPeriodicTask (ts i)) (periodicJobs ts) ∧
      ∀ i, ImplicitDeadline (ofPeriodicTask (ts i)) := by
  have step (i k) : (periodicJobs ts i (k + 1)).release =
      (periodicJobs ts i k).release + (ofPeriodicTask (ts i)).T := by
    simp [periodicJobs, ofPeriodicTask, release, Nat.succ_mul, add_assoc]
  refine ⟨⟨fun i k => ⟨(step i k).ge, le_rfl, ?_⟩, step⟩, fun _ => rfl⟩
  simp [periodicJobs, ofPeriodicTask, deadline, release, Nat.succ_mul, add_assoc]

/-- **Maximum number of jobs entirely due in a window.** For window length `L`, a task
has room for no job if `L < D`, and otherwise for `1 + floor ((L - D) / T)` jobs. A job
whose deadline coincides with the right endpoint counts. Its release must be at or after
the left endpoint, so work carried in from before the window is excluded.

Source: Davis and Burns, [§2.5, Eq. (1), PDF p. 6](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=6),
for the per-task multiplier of worst-case execution time in the demand bound. -/
def jobBound (τ : Task) (L : ℝ≥0) : ℕ :=
  if τ.D ≤ L then ⌊(L - τ.D) / τ.T⌋₊ + 1 else 0

/-- **Endpoint test for the window capacity.** Index `k` is below the window count exactly
when the deadline of the zero-origin periodic job with that index is at most the window length.

Source: Davis and Burns, [§2.5, Eq. (1), PDF p. 6](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=6),
for the per-task multiplier; the endpoint criterion is its arithmetic restatement. -/
theorem lt_jobBound_iff (τ : Task) (L : ℝ≥0) (k : ℕ) :
    k < jobBound τ L ↔ (k : ℝ≥0) * τ.T + τ.D ≤ L := by
  by_cases h : τ.D ≤ L
  · rw [jobBound, ite_eq_left h, Nat.lt_succ_iff, Nat.le_floor_iff (by positivity),
      le_div_iff₀ τ.hT, le_tsub_iff_right h]
  · simp only [jobBound, ite_eq_right h, Nat.not_lt_zero, false_iff]; exact fun fit =>
      h ((le_add_self : τ.D ≤ (k : ℝ≥0) * τ.T + τ.D).trans fit)

variable {n : ℕ} {tasks : Fin n → Task} {jobs : Fin n → ℕ → Job}

private theorem release_separation {τ : Task} {stream : ℕ → Job}
    (sep : ∀ k, (stream k).release + τ.T ≤ (stream (k + 1)).release) (k j : ℕ) :
    (stream k).release + (j : ℝ≥0) * τ.T ≤ (stream (k + j)).release := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact (add_le_add_left ih _).trans (sep (k + j))

/-- **Job indices released and due in a given window.** The set contains the job indices
of one task whose release is at least `a` and whose deadline is at most `a + L`, provided
the stream is admissible. The enumeration cutoff uses the minimum inter-arrival time and
the absolute right endpoint, not an assumed horizon on the input stream.

Source: Davis and Burns, [§§2.2, 2.5, Eq. (1), PDF pp. 4–6](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for sporadic streams and demand due in a window. The finite enumeration is given here. -/
def dueJobs (τ : Task) (stream : ℕ → Job) (a L : ℝ≥0) : Finset ℕ :=
  (Finset.range (jobBound τ (a + L))).filter fun k =>
    a ≤ (stream k).release ∧ (stream k).deadline ≤ a + L

/-- **Membership in the finite window enumeration.** If releases are at least `T` apart and
deadlines are at least `D` after release, the set retains precisely the jobs released at
or after `a` and due by `a + L`.

Source: Davis and Burns, [§2.5, Eq. (1), PDF p. 6](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=6),
for the jobs counted by the demand bound; exactness of the cutoff is proved here. -/
theorem mem_dueJobs_iff {τ : Task} {stream : ℕ → Job}
    (sep : ∀ k, (stream k).release + τ.T ≤ (stream (k + 1)).release)
    (due : ∀ k, (stream k).release + τ.D ≤ (stream k).deadline) (a L : ℝ≥0) (k : ℕ) :
    k ∈ dueJobs τ stream a L ↔ a ≤ (stream k).release ∧ (stream k).deadline ≤ a + L := by
  rw [dueJobs, Finset.mem_filter]; refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply Finset.mem_range.mpr; apply (lt_jobBound_iff ..).mpr
  have gap := release_separation sep 0 k
  rw [Nat.zero_add] at gap
  calc (k : ℝ≥0) * τ.T + τ.D ≤ (stream k).release + τ.D := by
         gcongr; exact (le_add_self.trans gap)
       _ ≤ (stream k).deadline := due k
       _ ≤ a + L := h.2

/-- **Job count for a sporadic stream in any translated window.** Releases are at least
`T` apart, and each deadline is at least `D` after release. The number released at or after
`a` and due by `a + L` does not exceed `jobBound`. No job-work bound or hypothesis on other
tasks is needed, and `D` may exceed `T`.

Source: Davis and Burns, [§2.5, Eq. (1), PDF p. 6](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=6),
for the per-task job multiplier. The bound on the concrete finite index set is proved here. -/
theorem card_dueJobs_le {τ : Task} {stream : ℕ → Job}
    (sep : ∀ k, (stream k).release + τ.T ≤ (stream (k + 1)).release)
    (due : ∀ k, (stream k).release + τ.D ≤ (stream k).deadline) (a L : ℝ≥0) :
    (dueJobs τ stream a L).card ≤ jobBound τ L := by
  classical
  let F := dueJobs τ stream a L
  by_cases hF : F.Nonempty
  · let k := F.min' hF
    have first : a ≤ (stream k).release := ((mem_dueJobs_iff sep due a L k).mp (F.min'_mem hF)).1
    have incl : F ⊆ (Finset.range (jobBound τ L)).image (fun j => k + j) := by
      intro j hj
      have le : k ≤ j := Finset.min'_le _ _ hj
      have gap := release_separation sep k (j - k)
      rw [Nat.add_sub_of_le le] at gap
      have last := ((mem_dueJobs_iff sep due a L j).mp hj).2
      have finish := (due j).trans last
      refine Finset.mem_image.mpr ⟨j - k, Finset.mem_range.mpr ((lt_jobBound_iff ..).mpr ?_),
        Nat.add_sub_of_le le⟩
      apply le_of_add_le_add_left (a := a)
      rw [← add_assoc]
      exact (add_le_add_left ((add_le_add_left first _).trans gap) _).trans finish
    exact (Finset.card_le_card incl).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  · change F.card ≤ _; rw [Finset.not_nonempty_iff_eq_empty.mp hF]; simp

/-- **A full-work periodic stream starting at an arbitrary origin.** Job `k` of task `i`
is released at `a + k * T`, requests `C` units, and is due `D` after release. All tasks
have the same origin `a`, but may have different parameters.

Source: Davis and Burns, [§2.2, PDF pp. 4–5](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for synchronous periodic releases and the task parameters. -/
def packedJobs {n : ℕ} (tasks : Fin n → Task) (a : ℝ≥0) (i : Fin n) (k : ℕ) : Job where
  release := a + k * (tasks i).T
  deadline := a + k * (tasks i).T + (tasks i).D
  work := (tasks i).C
  release_le_deadline := le_self_add

/-- **Periodic releases attain the window count exactly.** The full-work periodic stream
from `a` is admissible, and its jobs released and due in the window from `a` to `a + L`
are exactly the initial segment of indices of length `jobBound`. This also covers lengths
below the first deadline and equality at deadline boundaries.

Source: Davis and Burns, [§§2.2, 2.5, Eq. (1), PDF pp. 4–6](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=4),
for periodic releases and the demand bound; the realizing index set is proved here. -/
theorem packedJobs_attain {n : ℕ} (tasks : Fin n → Task) (a L : ℝ≥0) :
    Periodic tasks (packedJobs tasks a) ∧ ∀ i, dueJobs (tasks i) (packedJobs tasks a i) a L =
      Finset.range (jobBound (tasks i) L) := by
  have step (i k) : (packedJobs tasks a i (k + 1)).release =
      (packedJobs tasks a i k).release + (tasks i).T := by simp [packedJobs, add_mul, add_assoc]
  have per : Periodic tasks (packedJobs tasks a) :=
    ⟨fun i k => ⟨(step i k).ge, le_rfl, rfl⟩, step⟩
  refine ⟨per, fun i => ?_⟩
  ext k; rw [mem_dueJobs_iff (fun j => (per.1 i j).1) (fun j => (per.1 i j).2.2.ge),
    Finset.mem_range, lt_jobBound_iff]
  simp [packedJobs, add_assoc]

/-- **Maximum requested work from jobs entirely due in the window.** For an admissible
stream the sum of the work of all jobs released in the window and due by its end is at most
the sum of the per-task job bounds times the corresponding work limits. The synchronous
periodic stream starting at the left endpoint attains equality simultaneously for all tasks.

Source: Davis and Burns, [§2.5, Eq. (1), PDF p. 6](https://www-users.york.ac.uk/~rd17/papers/MPSurveyv4.9.pdf#page=6),
crediting Baruah, Mok and Rosier (1990) and Baruah, Rosier and Howell (1990) for processor
demand and load. This concerns requested work, not actual processor service. -/
theorem window_work_bound_attained (adm : Admissible tasks jobs) (a L : ℝ≥0) :
    (∑ i, ∑ k ∈ dueJobs (tasks i) (jobs i) a L, (jobs i k).work) ≤
      ∑ i, (jobBound (tasks i) L : ℝ≥0) * (tasks i).C ∧
    (∑ i, ∑ k ∈ dueJobs (tasks i) (packedJobs tasks a i) a L, (packedJobs tasks a i k).work) =
      ∑ i, (jobBound (tasks i) L : ℝ≥0) * (tasks i).C := by
  constructor
  · apply Finset.sum_le_sum; intro i _
    calc (∑ k ∈ dueJobs (tasks i) (jobs i) a L, (jobs i k).work) ≤
          ∑ _k ∈ dueJobs (tasks i) (jobs i) a L, (tasks i).C :=
            Finset.sum_le_sum (fun k _ => (adm i k).2.1)
         _ = ((dueJobs (tasks i) (jobs i) a L).card : ℝ≥0) * (tasks i).C := by simp
         _ ≤ _ := by
           gcongr
           exact card_dueJobs_le (fun j => (adm i j).1) (fun j => (adm i j).2.2.ge) a L
  · apply Finset.sum_congr rfl; intro i _
    rw [(packedJobs_attain tasks a L).2 i]; simp [packedJobs]

end Cslib.Scheduling.RealTime.SporadicTasks
