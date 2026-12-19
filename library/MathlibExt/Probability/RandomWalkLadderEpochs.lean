/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.CyclicLadderLemma
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Tactic

/-!
# Ladder epochs of a real random walk

An extended natural time represents a missing record without assigning it a fictitious height.
Observing when the running count of strict records first reaches a rank gives an adapted
construction. The next epoch is also the first strict upcrossing of the current record height.
-/

open MeasureTheory Set Filter
open scoped ENNReal
open MathlibExt.Probability.CyclicLadderLemma (IsStrictLadderIndex IsStrictLadderEpoch)
open MathlibExt.Probability.RandomWalkTailMeasurability (randomWalkPartialSum sigmaAlg meas_Xi)

namespace ProbabilityTheory.RandomWalk

variable {Ω : Type*}

open scoped Classical in
private noncomputable def numRecords (s : ℕ → ℝ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (IsStrictLadderIndex s)).card

private lemma num_zero (s : ℕ → ℝ) : numRecords s 0 = 0 := by simp [numRecords]

private lemma num_step (s : ℕ → ℝ) (n : ℕ) [Decidable (IsStrictLadderIndex s (n + 1))] :
    numRecords s (n + 1) = numRecords s n + if IsStrictLadderIndex s (n + 1) then 1 else 0 := by
  classical
  unfold numRecords
  have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) :=
    (Finset.insert_Icc_right_eq_Icc_succ (a := 1) (b := n) (show 1 ≤ n + 1 by omega)).symm
  rw [h]; by_cases hr : IsStrictLadderIndex s (n + 1) <;> simp [Finset.filter_insert, hr]

private lemma num_mono (s : ℕ → ℝ) : Monotone (numRecords s) := by
  classical
  exact monotone_nat_of_le_succ fun n ↦ by rw [num_step]; omega

/-- **Strict ascending ladder epoch.** The time $\tau_k^+$ is the first time by which $k$
strict records after time zero have occurred, or $\infty$ if there are fewer. Rank zero has
time zero.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[§5.4, Exercise 5.4.2, p. 299](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=307),
for the successive strict record times, with infinite waiting allowed. -/
public noncomputable def strictLadderTime (S : ℕ → Ω → ℝ) (k : ℕ) : Ω → WithTop ℕ :=
  hittingAfter (fun n ω ↦ numRecords (fun j ↦ S j ω) n) (Ici k) 0

private lemma time_le {S : ℕ → Ω → ℝ} {k n : ℕ} {ω : Ω} :
    strictLadderTime S k ω ≤ n ↔ k ≤ numRecords (fun j ↦ S j ω) n := by
  refine (hittingAfter_le_iff (u := fun n ω ↦ numRecords (fun j ↦ S j ω) n)
    (s := Ici k) (n := 0) (i := n) (ω := ω)).trans ?_
  exact ⟨fun ⟨j, hj, hk⟩ ↦ hk.trans (num_mono _ hj.2), fun hk ↦ ⟨n, ⟨Nat.zero_le _, le_rfl⟩, hk⟩⟩

private lemma time_zero (S : ℕ → Ω → ℝ) (ω : Ω) : strictLadderTime S 0 ω = 0 :=
  le_antisymm (time_le.2 (Nat.zero_le _)) bot_le

private lemma time_mono (S : ℕ → Ω → ℝ) (ω : Ω) : Monotone (fun k ↦ strictLadderTime S k ω) := by
  intro i j hij
  exact hittingAfter_apply_anti (fun n ω ↦ numRecords (fun j ↦ S j ω) n) 0 ω (Ici_subset_Ici.2 hij)

private lemma finite_rank {S : ℕ → Ω → ℝ} {k n : ℕ} {ω : Ω} :
    strictLadderTime S (k + 1) ω = n ↔ IsStrictLadderEpoch (fun j ↦ S j ω) (k + 1) n := by
  classical
  cases n with
  | zero =>
    have hh : ¬ strictLadderTime S (k + 1) ω ≤ (0 : ℕ) := by rw [time_le, num_zero]; omega
    exact iff_of_false (fun he ↦ hh he.le) (fun he ↦ (Nat.lt_irrefl 0) he.1.1)
  | succ n =>
    have hl : strictLadderTime S (k + 1) ω = ↑(n + 1) ↔
        strictLadderTime S (k + 1) ω ≤ ↑(n + 1) ∧ ¬strictLadderTime S (k + 1) ω ≤ ↑n := by
      rw [eq_iff_le_not_lt]
      simp only [Nat.cast_add, Nat.cast_one]
      exact and_congr_right fun _ ↦ not_congr (ENat.lt_natCast_add_one_iff (m := _) (n := n))
    rw [hl, time_le, time_le]
    change _ ↔ IsStrictLadderIndex _ (n + 1) ∧ numRecords _ (n + 1) = k + 1
    rw [num_step]; split_ifs <;> simp_all; omega

private lemma count_increases {s : ℕ → ℝ} {m n : ℕ} (hmax : ∀ j ≤ m, s j ≤ s m) (hmn : m ≤ n) :
    numRecords s m < numRecords s n ↔ ∃ j, m < j ∧ j ≤ n ∧ s m < s j := by
  classical
  constructor
  · contrapose!
    intro h
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hh : ¬IsStrictLadderIndex s (n + 1) :=
        fun hr ↦ (h _ (by omega) le_rfl).not_gt (hr.2 m (by omega))
      rw [num_step, ite_eq_right hh, Nat.add_zero]; exact ih (fun j hj hjn ↦ h _ hj (by omega))
  · rintro ⟨j, hmj, hjn, hj⟩
    have hex : ∃ l, m < l ∧ s m < s l := ⟨j, hmj, hj⟩
    let l := Nat.find hex
    obtain ⟨hml, hsl⟩ := Nat.find_spec hex
    have hlj : l ≤ j := Nat.find_min' hex ⟨hmj, hj⟩
    have hr : IsStrictLadderIndex s l := by
      refine ⟨by change 0 < Nat.find hex; omega, fun i hil ↦ ?_⟩
      by_cases hi : i ≤ m
      · exact (hmax _ hi).trans_lt hsl
      · have h := Nat.find_min hex (show i < Nat.find hex from hil)
        exact (le_of_not_gt fun hsi ↦ h ⟨by omega, hsi⟩).trans_lt hsl
    obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero hr.1.ne'
    have hml' : m ≤ l' := by change m < l at hml; omega
    refine (num_mono s hml').trans_lt ((show numRecords s l' < numRecords s l from ?_).trans_le
      (num_mono s (hlj.trans hjn)))
    have hr' : IsStrictLadderIndex s (l' + 1) := by simpa only [hl'] using hr
    rw [hl', num_step, ite_eq_left hr']; omega

/-- **Finite ladder times and first upcrossings.** The zeroth ladder time is zero. For $k\ge1$,
$\tau_k^+=n$ exactly when $n$ is a strict record with $k$ strict records in $1,\ldots,n$.
After a finite ladder time $m$ the next is the first $j>m$ with $S_j>S_m$; after an infinite
ladder time all subsequent ladder times are infinite.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[§5.4, Exercise 5.4.2, p. 299](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=307).
The rank characterization and recursion are pathwise and do not need independence. -/
public theorem strictLadderTime_spec (S : ℕ → Ω → ℝ) (ω : Ω) :
    strictLadderTime S 0 ω = 0 ∧
    (∀ k n : ℕ, strictLadderTime S (k + 1) ω = n ↔ IsStrictLadderEpoch (fun j ↦ S j ω) (k + 1) n) ∧
    (∀ k m : ℕ, strictLadderTime S k ω = m → strictLadderTime S (k + 1) ω =
      hittingAfter S (Ioi (S m ω)) (m + 1) ω) ∧
    (∀ k l, k ≤ l → strictLadderTime S k ω = ⊤ → strictLadderTime S l ω = ⊤) := by
  refine ⟨time_zero S ω, fun _ _ ↦ finite_rank, ?_,
    fun k l h hk ↦ top_unique (hk ▸ time_mono S ω h)⟩
  intro k m hk
  have hspec : numRecords (fun j ↦ S j ω) m = k ∧ ∀ j ≤ m, S j ω ≤ S m ω := by
    cases k with
    | zero =>
      rw [time_zero] at hk
      have hm : m = 0 := by simpa using hk.symm
      subst m; simp [num_zero]
    | succ k =>
      have hr := finite_rank.1 hk
      refine ⟨hr.2, fun j hj ↦ ?_⟩
      rcases hj.lt_or_eq with h | rfl
      · exact (hr.1.2 _ h).le
      · rfl
  have he (n : ℕ) : strictLadderTime S (k + 1) ω ≤ n ↔
      hittingAfter S (Ioi (S m ω)) (m + 1) ω ≤ n := by
    refine time_le.trans ((Iff.trans ?_) (hittingAfter_le_iff (u := S) (s := Ioi (S m ω))
      (n := m + 1) (i := n) (ω := ω)).symm)
    by_cases h : m ≤ n
    · simpa only [← hspec.1, Nat.succ_le_iff, Set.mem_Icc, Set.mem_Ioi, and_assoc] using
        (count_increases hspec.2 h)
    · have hn := (num_mono (fun j ↦ S j ω) (by omega : n ≤ m)).trans_eq hspec.1
      simp only [mem_Icc, mem_Ioi]; omega
  exact WithTop.eq_of_forall_le_coe_iff he

/-- **Height at a finite ascending ladder epoch.** On the event $\tau_k^+<\infty$ the height
$H_k^+$ is the walk value $S_{\tau_k^+}$. No height is assigned to a missing record.

Source: Alsmeyer, *The Ladder Variables of a Markov Random Walk*,
[§1, p. 2](https://www.uni-muenster.de/Stochastik/alsmeyer/MRWLadder.pdf#page=2), for the
ordinary random walk. -/
@[expose] public noncomputable def strictLadderHeight (S : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω)
    (h : strictLadderTime S k ω ≠ ⊤) : ℝ := S ((strictLadderTime S k ω).untop h) ω

/-- **Stopping-time property of the strict ladder epochs.** Each strict ascending ladder epoch
of a real adapted process in discrete time is a stopping time, whether or not it is finite.

Source: Alsmeyer, *The Ladder Variables of a Markov Random Walk*,
[§1, (1.3), p. 3](https://www.uni-muenster.de/Stochastik/alsmeyer/MRWLadder.pdf#page=3), for
successive record times; the stopping-time assertion here only uses adaptedness. -/
public theorem isStoppingTime_strictLadderTime {m₀ : MeasurableSpace Ω} {F : Filtration ℕ m₀}
    {S : ℕ → Ω → ℝ} (hS : Adapted F S) (k : ℕ) : IsStoppingTime F (strictLadderTime S k) := by
  classical
  have hnum : Adapted F (fun n ω ↦ numRecords (fun j ↦ S j ω) n) := by
    intro n
    simp only [numRecords, Finset.card_filter]
    refine Finset.measurable_fun_sum _ fun j hj ↦
      Measurable.ite ?_ measurable_const measurable_const
    have hjn := (Finset.mem_Icc.1 hj).2
    have hR : {ω | IsStrictLadderIndex (fun l ↦ S l ω) j} =
        ⋂ i : Fin j, {ω | S i ω < S j ω} := by
      have hjpos : 0 < j := (Finset.mem_Icc.1 hj).1
      ext ω; simp [IsStrictLadderIndex, hjpos, Fin.forall_iff]
    rw [hR]
    exact MeasurableSet.iInter fun i ↦ measurableSet_lt
      ((hS i).mono (F.mono (i.2.le.trans hjn)) le_rfl) ((hS j).mono (F.mono hjn) le_rfl)
  exact hnum.isStoppingTime_hittingAfter measurableSet_Ici

/-- **Weak descending passage and survival.** Starting at time one, let $\tau$ be the first
visit of the walk to $(-\infty,0]$, with $\tau=\infty$ if it never occurs. For measurable steps
the event $\{\tau>n\}$ is measurable and
$\Pr(\tau>n)=\Pr(S_1>0,\ldots,S_n>0)$ for every $n$, including $\Pr(\tau>0)=1$.

Source: Majumdar and Ziff, *Universal Record Statistics of Random Walks and Lévy Flights*,
[discussion preceding (4), p. 2](https://www.lptms.universite-paris-saclay.fr/satya-majumdar/files/2010/12/MajumdarZiff08.pdf#page=2),
for survival and first passage in a continuous symmetric walk. The present weak descending
convention counts a return to zero as a hit and also allows steps with atoms. -/
public theorem weakDescending_survival [MeasurableSpace Ω] (X : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (X i)) (P : Measure Ω) [IsProbabilityMeasure P] :
    let S := randomWalkPartialSum X
    let τ := hittingAfter S (Iic 0) 1
    (∀ n : ℕ, {ω | (n : WithTop ℕ) < τ ω} = {ω | ∀ j ∈ Icc 1 n, 0 < S j ω}) ∧
      (∀ n : ℕ, MeasurableSet {ω | (n : WithTop ℕ) < τ ω}) ∧
      (∀ n : ℕ, P {ω | (n : WithTop ℕ) < τ ω} = P {ω | ∀ j ∈ Icc 1 n, 0 < S j ω}) ∧
      P {ω | (0 : WithTop ℕ) < τ ω} = 1 := by
  intro S τ
  have he (n : ℕ) : {ω | (n : WithTop ℕ) < τ ω} = {ω | ∀ j ∈ Icc 1 n, 0 < S j ω} := by
    ext ω; change _ < τ ω ↔ _
    rw [← not_le]
    exact (hittingAfter_le_iff (u := S) (s := Iic 0) (n := 1) (i := n) (ω := ω)).not.trans
      (by simp [mem_Iic])
  refine ⟨he, ?_, fun n ↦ congrArg P (he n), by simpa using congrArg P (he 0)⟩
  have hs : Adapted (⊤ : Filtration ℕ ‹MeasurableSpace Ω›) S := fun n ↦
    Finset.measurable_fun_sum _ fun i _ ↦ hm i
  exact fun n ↦ (hs.isStoppingTime_hittingAfter measurableSet_Iic).measurableSet_gt n

private def before [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq n := ⨆ i ∈ Iio n, sigmaAlg X i
  mono' _ _ h := iSup_le fun _i ↦ iSup_le fun hi ↦ le_biSup _ (lt_of_lt_of_le hi h)
  le' _ := iSup_le fun i ↦ iSup_le fun _ ↦ (hm i).comap_le

private lemma walk_adapted [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} (hm : ∀ i, Measurable (X i)) :
    Adapted (before hm) (randomWalkPartialSum X) := by
  intro n
  exact Finset.measurable_fun_sum _ fun i hi ↦
    (comap_measurable (X i)).mono (le_biSup (sigmaAlg X) (Finset.mem_range.1 hi : i ∈ Iio n)) le_rfl

private lemma finite_succ {S : ℕ → Ω → ℝ} {k : ℕ} {ω : Ω} :
    strictLadderTime S (k + 1) ω ≠ ⊤ ↔
      ∃ m : ℕ, strictLadderTime S k ω = m ∧ ∃ j, m < j ∧ S m ω < S j ω := by
  obtain ⟨_, _, hrec, htop⟩ := strictLadderTime_spec S ω
  by_cases ht : strictLadderTime S k ω = ⊤
  · simp [ht, htop _ (k + 1) (by omega) ht]
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 ht
  rw [hrec k m hm.symm, ← hm]
  refine (hittingAfter_eq_top_iff (u := S) (n := m + 1) (s := Ioi (S m ω)) (ω := ω)).not.trans ?_
  simp

/-- **Defective renewal of strict ladder epochs.**
Let $S_0=0$ and let $S_n$ be the partial sums of i.i.d. real increments. Write $\tau_k^+$ for
the $k$-th strict ascending ladder epoch, with $\tau_0^+=0$ and a missing epoch equal to $\infty$.
If $p=\Pr(\exists n\ge 1:S_n>0)$, then $\Pr(\tau_k^+<\infty)=p^k$ for every integer $k\ge 0$.

Source: Durrett, *Probability: Theory and Examples*, 5th ed.,
[§5.8, Example 5.8.14, p. 328](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=336),
for the independent restart at finite strict records in the queue example; the finiteness
formula here holds for arbitrary real i.i.d. steps. -/
public theorem measure_finite_strictLadderTime [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (k : ℕ) :
    let S := randomWalkPartialSum X
    P {ω | strictLadderTime S k ω ≠ ⊤} = P {ω | ∃ j, 0 < S j ω} ^ k := by
  intro S
  let C : Set (ℕ → ℝ) := {x | ∃ j, 0 < ∑ i ∈ Finset.range j, x i}
  have hC : MeasurableSet C := by
    rw [show C = ⋃ j : ℕ, {x | 0 < ∑ i ∈ Finset.range j, x i} by ext; simp [C]]
    exact MeasurableSet.iUnion fun j ↦ measurableSet_lt measurable_const
      (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i)
  let B (m : ℕ) := (fun ω i ↦ X (m + i) ω) ⁻¹' C
  have hB (m : ℕ) : MeasurableSet[⨆ i ∈ Ici m, sigmaAlg X i] (B m) := by
    let : MeasurableSpace Ω := ⨆ i ∈ Ici m, sigmaAlg X i
    exact hC.preimage (Measurable.of_eval fun i ↦ meas_Xi X m (m + i) (by omega))
  have hshift (m : ℕ) : P (B m) = P {ω | ∃ j, 0 < S j ω} := by
    exact (IdentDistrib.pi (fun i ↦ (hid (m + i)).trans (hid i).symm)
      (hi.precomp (add_right_injective m)) hi).measure_mem_eq hC
  have hadd (m d : ℕ) (ω : Ω) : S (m + d) ω = S m ω + ∑ i ∈ Finset.range d, X (m + i) ω :=
    Finset.sum_range_add _ _ _
  induction k with
  | zero => simp [time_zero]
  | succ k ih =>
    let A (m : ℕ) := {ω | strictLadderTime S k ω = m}
    have ha (m : ℕ) : MeasurableSet[(before hm) m] (A m) :=
      (isStoppingTime_strictLadderTime (walk_adapted hm) k).measurableSet_eq m
    have hb (m : ℕ) : MeasurableSet (B m) := hC.preimage (Measurable.of_eval (fun i ↦ hm _))
    have hdisj : Pairwise (Function.onFun Disjoint A) := by
      intro m n hne
      exact Set.disjoint_left.2 fun _ hm hn ↦ hne (WithTop.coe_injective (hm.symm.trans hn))
    have hun : {ω | strictLadderTime S (k + 1) ω ≠ ⊤} = ⋃ m, A m ∩ B m := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, finite_succ]
      constructor
      · rintro ⟨m, hm, j, hj, hs⟩
        refine ⟨m, hm, j - m, ?_⟩
        have := hadd m (j - m) ω; rw [Nat.add_sub_of_le hj.le] at this; linarith
      · rintro ⟨m, hm, d, hd⟩
        have hpos : 0 < d := by by_contra! h; interval_cases d; simp at hd
        exact ⟨m, hm, m + d, by omega, by rw [hadd]; linarith⟩
    have ham : ∀ m, MeasurableSet (A m) := fun m ↦ (before hm).le m _ (ha m)
    have hsum : P {ω | strictLadderTime S k ω ≠ ⊤} = ∑' m, P (A m) := by
      rw [← measure_iUnion hdisj ham]; congr 1; ext ω
      simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, WithTop.ne_top_iff_exists]; simp [eq_comm]
    calc
      _ = ∑' m, P (A m ∩ B m) := by
        rw [hun]
        apply measure_iUnion (fun i j h ↦ (hdisj h).mono inter_subset_left inter_subset_left)
        exact fun m ↦ (ham m).inter (hb m)
      _ = ∑' m, P (A m) * P {ω | ∃ j, 0 < S j ω} := by
        apply tsum_congr; intro m
        have hd : Disjoint (Iio m) (Ici m) := Iio_disjoint_Ici le_rfl
        have hI := indep_iSup_of_disjoint (fun i ↦ (hm i).comap_le) hi hd
        rw [← hshift m]; exact (hI.indepSet_of_measurableSet (ha m) (hB m)).measure_inter_eq_mul
      _ = _ := by rw [ENNReal.tsum_mul_right, ← hsum, ih, pow_succ]

end ProbabilityTheory.RandomWalk
