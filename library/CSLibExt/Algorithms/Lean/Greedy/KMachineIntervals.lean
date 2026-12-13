/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.IntervalScheduling
public import CSLibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachinesDefs
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Sort

/-!
# Maximum-cardinality interval selection on identical machines

Sort job identifiers by start time and tentatively retain each arrival. In an overload,
remove an active job with latest finish, including the new arrival as a candidate. The
final set has maximum cardinality. For proper intervals `s j < f j` a second scan assigns
it to actual machine indices. Intervals are half-open; distinct identifiers may have
identical endpoints.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.IntervalSelection

open Finset

variable {J T : Type*} [LinearOrder J] [LinearOrder T]

/-- **Active intervals in a selected family.** At time `t` count a job from its start
inclusive to its finish exclusive. A job finishing exactly at `t` no longer occupies
a machine; different identifiers with the same endpoints both count.

Source: Gawrychowski and Pokorski, [§1, p. 2](https://arxiv.org/pdf/2203.14310v2#page=2), for
the identical-machine interval selection problem. We use half-open intervals. -/
def active (s f : J → T) (A : Finset J) (t : T) := A.filter fun j => s j ≤ t ∧ t < f j

omit [LinearOrder J] in
private lemma memActive {s f : J → T} {A : Finset J} {j : J} {t : T} :
    j ∈ active s f A t ↔ j ∈ A ∧ s j ≤ t ∧ t < f j := mem_filter

/-- **Capacity bound at all times.** A family has depth at most `k` if it contains at
most `k` active intervals at each time. For proper intervals this is equivalent to an
assignment to `k` identical machines, as proved below.

Source: Gawrychowski and Pokorski, [§3, p. 8](https://arxiv.org/pdf/2203.14310v2#page=8), for
the multiple-machine model. The capacity formulation is used here. -/
def Fits (s f : J → T) (k : ℕ) (A : Finset J) : Prop := ∀ t, (active s f A t).card ≤ k

omit [LinearOrder J] in
private lemma filter_mono {s f : J → T} {A B : Finset J} (sub : A ⊆ B) (t : T) :
    active s f A t ⊆ active s f B t := fun _ h => memActive.mpr ⟨sub (memActive.mp h).1,
      (memActive.mp h).2⟩

private lemma depth_insert_le (s f : J → T) (A : Finset J) (x : J) (t : T) :
    (active s f (insert x A) t).card ≤ (active s f A t).card + 1 := by
  apply le_trans (card_le_card (t := insert x (active s f A t)) ?_) (card_insert_le ..)
  intro j hj; obtain ⟨mem,live⟩ := memActive.mp hj
  rcases mem_insert.mp mem with rfl | mem
  · exact mem_insert_self ..
  · exact mem_insert_of_mem (memActive.mpr ⟨mem,live⟩)

private lemma active_erase (s f : J → T) (A : Finset J) (v : J) (t : T) :
    active s f (A.erase v) t = (active s f A t).erase v := by
  ext j; simp only [memActive,mem_erase]; tauto

/-- **Latest-finishing active interval.** Choose an activity attaining the greatest finish
in a nonempty set, taking the smallest identifier when several finishes tie.

Source: Gawrychowski and Pokorski, [§3, p. 8](https://arxiv.org/pdf/2203.14310v2#page=8), for
the scheduling model; this deletion choice is used in our start-time sweep. -/
def latest (f : J → T) (A : Finset J) (h : A.Nonempty) : J :=
  let endTime := A.sup' h f
  let candidates := A.filter (fun j => f j = endTime)
  candidates.min' (by
    obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup' h f
    exact ⟨j,mem_filter.mpr ⟨hj,eq.symm⟩⟩)

private theorem latest_spec (f : J → T) (A : Finset J) (h : A.Nonempty) :
    latest f A h ∈ A ∧ ∀ j ∈ A, f j ≤ f (latest f A h) := by
  unfold latest
  obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup' h f
  have mem := min'_mem (A.filter (fun j => f j = A.sup' h f)) ⟨j,mem_filter.mpr ⟨hj,eq.symm⟩⟩
  obtain ⟨inside,val⟩ := mem_filter.mp mem
  exact ⟨inside,fun j hj => (le_sup' f hj).trans_eq val.symm⟩

/-- **Start-time sweep with latest-finish deletion.** Tentatively insert the next job.
If too many retained intervals cover its start, remove the active one finishing last;
equal finish times are resolved by identifier. The result retains completed intervals.

Source: Gawrychowski and Pokorski, [§3, p. 8](https://arxiv.org/pdf/2203.14310v2#page=8),
for the identical-machine objective and its finish-ordered greedy rule. This start-time
sweep and its exchange proof are formalized here. -/
def sweep (s f : J → T) (k : ℕ) : Finset J → List J → Finset J
  | A, [] => A
  | A, x :: rest =>
    let B := insert x A
    let live := active s f B (s x)
    if excess : k < live.card then
      sweep s f k (B.erase (latest f live (card_pos.mp (by omega)))) rest
    else sweep s f k B rest

-- Before the arrival, earlier kept jobs already fit and no future arrival is live.
private lemma before_arrival {s f : J → T} {A Q : Finset J} {x : J} {rest : List J} {t : T}
    (sub : Q ⊆ insert x A ∪ rest.toFinset) (early : t < s x)
    (later : ∀ j ∈ rest, s x ≤ s j) : active s f Q t ⊆ active s f A t := by
  intro j hj
  obtain ⟨mem,lo,hi⟩ := memActive.mp hj
  rcases mem_union.mp (sub mem) with h | h
  · rcases mem_insert.mp h with rfl | h
    · exact (early.not_ge lo).elim
    · exact memActive.mpr ⟨h,lo,hi⟩
  · exact (early.not_ge ((later _ (List.mem_toFinset.mp h)).trans lo)).elim

-- Once a start has passed, active members of the prefix can only disappear.
omit [LinearOrder J] in
private lemma after_start {s f : J → T} {B : Finset J} {u t : T}
    (bound : ∀ j ∈ B, s j ≤ u) (ut : u ≤ t) : active s f B t ⊆ active s f B u := by
  intro j h; obtain ⟨mem,_,hi⟩ := memActive.mp h
  exact memActive.mpr ⟨mem,bound _ mem,ut.trans_lt hi⟩

private lemma erase_fits {s f : J → T} {k : ℕ} {A : Finset J} {x v : J}
    (fit : Fits s f k A) (earlier : ∀ j ∈ A, s j ≤ s x)
    (member : v ∈ active s f (insert x A) (s x)) : Fits s f k ((insert x A).erase v) := by
  intro t; by_cases late : s x ≤ t
  · have sub := after_start (s := s) (f := f) (B := (insert x A).erase v) (t := t)
      (u := s x) (fun j hj => (mem_insert.mp (mem_erase.mp hj).2).elim
        (fun eq => eq ▸ le_rfl) (earlier j)) late
    apply (card_le_card sub).trans
    rw [active_erase,card_erase_of_mem member]
    have h := depth_insert_le s f A x (s x); have := fit (s x); omega
  · apply le_trans (card_le_card (before_arrival (rest := []) (x := x) (A := A)
      (fun j hj => mem_union_left _ (mem_erase.mp hj).2) (lt_of_not_ge late) (by simp))) (fit t)

private lemma exchange {s f : J → T} {k : ℕ} {A Q : Finset J} {x v : J} {rest : List J}
    (fit : Fits s f k A) (qfit : Fits s f k Q) (later : ∀ j ∈ rest, s x ≤ s j)
    (sub : Q ⊆ insert x A ∪ rest.toFinset) (excess : k < (active s f (insert x A) (s x)).card)
    (hv : v ∈ active s f (insert x A) (s x))
    (last : ∀ j ∈ active s f (insert x A) (s x), f j ≤ f v) :
    ∃ R ⊆ (insert x A).erase v ∪ rest.toFinset, Fits s f k R ∧ Q.card ≤ R.card := by
  classical
  by_cases inQ : v ∈ Q
  · have absent : ¬active s f (insert x A) (s x) ⊆ Q := by
      intro inc; have le := filter_mono (s := s) (f := f) inc (s x)
      have eq : active s f (active s f (insert x A) (s x)) (s x) =
          active s f (insert x A) (s x) := by
        ext j; simp [memActive]
      rw [eq] at le; exact excess.not_ge ((card_le_card le).trans (qfit (s x)))
    obtain ⟨w,hw,out⟩ := Finset.not_subset.mp absent
    have ne : w ≠ v := fun h => out (h ▸ inQ)
    let R := insert w (Q.erase v)
    have subR : R ⊆ (insert x A).erase v ∪ rest.toFinset := by
      intro j hj; rcases mem_insert.mp hj with rfl | hj
      · exact mem_union_left _ (mem_erase.mpr ⟨ne,(memActive.mp hw).1⟩)
      · rcases mem_union.mp (sub (mem_erase.mp hj).2) with b | b
        · exact mem_union_left _ (mem_erase.mpr ⟨(mem_erase.mp hj).1,b⟩)
        · exact mem_union_right _ b
    refine ⟨R,subR,?_,by simp [R,out,inQ,ne]; omega⟩
    intro t; by_cases late : s x ≤ t
    · by_cases wLive : s w ≤ t ∧ t < f w
      · have vLive : v ∈ active s f Q t := memActive.mpr ⟨inQ,
          (memActive.mp hv).2.1.trans late,wLive.2.trans_le (last w hw)⟩
        have le := depth_insert_le s f (Q.erase v) w t
        rw [active_erase, card_erase_of_mem vLive] at le
        exact le.trans (by have := qfit t; have := card_pos.mpr ⟨_,vLive⟩; omega)
      · apply le_trans (card_le_card (s := active s f R t) (t := active s f Q t) ?_) (qfit _)
        intro j hj; obtain ⟨mem,live⟩ := memActive.mp hj
        rcases mem_insert.mp mem with rfl | h
        · exact (wLive live).elim
        · exact memActive.mpr ⟨(mem_erase.mp h).2,live⟩
    · refine (card_le_card (before_arrival (A := A) (x := x) (rest := rest) ?_
        (lt_of_not_ge late) later)).trans (fit t)
      exact subR.trans (Finset.union_subset_union (erase_subset ..) (Subset.rfl))
  · refine ⟨Q,?_,qfit,le_rfl⟩
    intro j hj; rcases mem_union.mp (sub hj) with b | b
    · exact mem_union_left _ (mem_erase.mpr ⟨fun eq => inQ (eq ▸ hj),b⟩)
    · exact mem_union_right _ b

private lemma sweep_spec (s f : J → T) (k : ℕ) (A : Finset J) (l : List J)
    (fit : Fits s f k A) (early : ∀ j ∈ A, ∀ i ∈ l, s j ≤ s i)
    (sorted : l.Pairwise fun i j => s i ≤ s j) :
    let P := sweep s f k A l
    P ⊆ A ∪ l.toFinset ∧ Fits s f k P ∧
      ∀ Q ⊆ A ∪ l.toFinset, Fits s f k Q → Q.card ≤ P.card := by
  induction l generalizing A with
  | nil => simpa only [sweep, List.toFinset_nil, union_empty] using
      (show A ⊆ A ∧ Fits s f k A ∧ ∀ Q ⊆ A, Fits s f k Q → Q.card ≤ A.card from
        ⟨Subset.rfl,fit,fun _ h _ => card_le_card h⟩)
  | cons x l ih =>
    let B := insert x A
    let L := active s f B (s x)
    have ambient : A ∪ (x :: l).toFinset = B ∪ l.toFinset := by ext; simp [B]
    obtain ⟨later,sortedTail⟩ := List.pairwise_cons.mp sorted
    have old (j) (hj : j ∈ A) := early j hj x List.mem_cons_self
    have prior (j) (hj : j ∈ B) (i) (hi : i ∈ l) : s j ≤ s i := by
      rcases mem_insert.mp hj with rfl | h
      · exact later i hi
      · exact (old j h).trans (later i hi)
    rw [ambient]; simp only [sweep]
    split
    next overflow =>
      let v := latest f L (card_pos.mp (by change 0 < (active s f (insert x A) (s x)).card; omega))
      have valid : v ∈ L ∧ ∀ j ∈ L, f j ≤ f v := latest_spec ..
      obtain ⟨inside,feas,best⟩ := ih (B.erase v) (erase_fits fit old valid.1)
        (fun j hj => prior j (mem_erase.mp hj).2) sortedTail
      refine ⟨inside.trans (Finset.union_subset_union (erase_subset ..) Subset.rfl),feas,?_⟩
      intro Q sub qfit
      obtain ⟨R,subR,fitR,le⟩ := exchange fit qfit later sub overflow valid.1 valid.2
      exact le.trans (best R subR fitR)
    next capacity =>
      have fb : Fits s f k B := by
        intro t; by_cases late : s x ≤ t
        · have le := after_start (s := s) (f := f) (B := B) (t := t) (u := s x) (by
            intro j hj; rcases mem_insert.mp hj with rfl | h
            · exact le_rfl
            · exact old j h) late
          exact (card_le_card le).trans (Nat.le_of_not_lt capacity)
        · exact (card_le_card (before_arrival (A := A) (x := x) (rest := l)
            (subset_union_left (s₂ := l.toFinset)) (lt_of_not_ge late) later)).trans (fit t)
      exact ih B fb prior sortedTail

/-- **Select a largest family of intervals at depth at most `k`.** Sort arbitrary input
identifiers by start, then run the latest-finish deletion sweep. Distinct identifiers
can denote the same interval; a repeated identifier still denotes the same job.

Source: Gawrychowski and Pokorski, [§1, p. 2](https://arxiv.org/pdf/2203.14310v2#page=2), for
the unweighted identical-machine problem. This sweep implementation is proved here. -/
def select (s f : J → T) (k : ℕ) (jobs : List J) : Finset J :=
  sweep s f k ∅ (jobs.mergeSort fun i j => decide (s i ≤ s j))

omit [LinearOrder J] in
private theorem by_start (s : J → T) (jobs : List J) :
    (jobs.mergeSort (fun i j => decide (s i ≤ s j))).Pairwise fun i j => s i ≤ s j := by
  have h := List.pairwise_mergeSort (le := fun i j => decide (s i ≤ s j))
    (fun (i j k : J) h₁ h₂ => by
      simpa only [decide_eq_true_eq] using le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂))
    (fun i j => by simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total (s i) (s j)) jobs
  simpa only [decide_eq_true_eq] using h

/-- **Cardinality optimum against all depth-feasible subfamilies.** The returned set
is contained in the input, obeys capacity at every time, and has at least as many jobs
as any other depth-feasible subset. An overflow exchange may replace the evicted job
in a competitor by another interval covering that same start time.

Source: Gawrychowski and Pokorski, [§3, p. 8](https://arxiv.org/pdf/2203.14310v2#page=8), for
the multiple-machine optimum. The start-time deletion exchange is proved here. -/
theorem select_spec (s f : J → T) (k : ℕ) (jobs : List J) :
    let P := select s f k jobs
    P ⊆ jobs.toFinset ∧ Fits s f k P ∧
      ∀ Q ⊆ jobs.toFinset, Fits s f k Q → Q.card ≤ P.card := by
  let l := jobs.mergeSort fun i j => decide (s i ≤ s j)
  have eq : l.toFinset = jobs.toFinset := by
    ext i; simpa only [List.mem_toFinset] using (List.mergeSort_perm jobs _).mem_iff (a := i)
  have h := sweep_spec s f k ∅ l (by intro t; simp [active]) (by simp) (by_start s jobs)
  dsimp only at h ⊢; rw [empty_union,eq] at h; exact h

/-- **Legal assignment to identical machines.** Each selected job receives an index
strictly less than `k`. Jobs of the same index have half-open compatible intervals,
using the same `IntervalCompatible` predicate as the single-machine scheduler. Values
on jobs outside the selection do not matter.

Source: Gawrychowski and Pokorski, [§1, p. 2](https://arxiv.org/pdf/2203.14310v2#page=2), for
partitioning the selected activities among the identical machines. -/
def Assigned (s f : J → T) (k : ℕ) (A : Finset J) (machine : J → ℕ) : Prop :=
  (∀ j ∈ A, machine j < k) ∧ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → machine i = machine j →
    TimeM.IntervalCompatible s f i j

/-- **Machine feasibility implies the depth bound.** At a common time the machine
indices of active jobs are distinct. Therefore no feasible competitor can retain more
than `k` intervals covering that time.

Source: Gawrychowski and Pokorski, [§3, p. 8](https://arxiv.org/pdf/2203.14310v2#page=8), for
the identical-machine feasibility condition. -/
theorem Assigned.fits {s f : J → T} {k : ℕ} {A : Finset J} {machine : J → ℕ}
    (ok : Assigned s f k A machine) : Fits s f k A := by
  intro t
  have map {i} (h : i ∈ active s f A t) : machine i ∈ range k :=
    mem_range.mpr (ok.1 _ (memActive.mp h).1)
  have inj : Set.InjOn machine (active s f A t : Set J) := by
    intro i hi j hj eq; by_contra ne
    obtain ⟨mi,si,fi⟩ := memActive.mp hi; obtain ⟨mj,sj,fj⟩ := memActive.mp hj
    rcases ok.2 _ mi _ mj ne eq with a | b
    · exact fi.not_ge (a.trans sj)
    · exact fj.not_ge (b.trans si)
  have sub : (active s f A t).image machine ⊆ range k := by
    intro j hj; obtain ⟨i,hi,rfl⟩ := mem_image.mp hj; exact map hi
  simpa only [card_image_of_injOn inj,card_range] using card_le_card sub

/-- **Assign machine indices in increasing start order.** The input list is in reverse
start order, so the tail is assigned first. For a new job choose the smallest machine
not in use at its start. The fallback index `k` is never assigned on a depth-feasible
proper input. An identifier already in the tail is skipped.

Source: Gawrychowski and Pokorski, [§3, p. 8](https://arxiv.org/pdf/2203.14310v2#page=8), for
assigning compatible intervals on identical machines; this certificate pass is proved here. -/
def assign (s f : J → T) (k : ℕ) : List J → J → ℕ
  | [] => fun _ => k
  | x :: l =>
    let m := assign s f k l
    if x ∈ l then m else
      let free := range k \ (active s f l.toFinset (s x)).image m
      Function.update m x (if h : free.Nonempty then free.min' h else k)

private theorem assign_spec (s f : J → T) (k : ℕ) (l : List J)
    (ord : l.Pairwise fun i j => s j ≤ s i) (proper : ∀ j ∈ l, s j < f j)
    (fit : Fits s f k l.toFinset) : Assigned s f k l.toFinset (assign s f k l) := by
  induction l with
  | nil => simp [Assigned]
  | cons x l ih =>
    let A := l.toFinset
    let m := assign s f k l
    have sub : A ⊆ (x :: l).toFinset := by rw [List.toFinset_cons]; exact subset_insert ..
    obtain ⟨bound,compatible⟩ := ih (List.pairwise_cons.mp ord).2
      (fun i hi => proper i (List.mem_cons_of_mem _ hi))
      (fun t => (card_le_card (filter_mono sub t)).trans (fit t))
    by_cases seen : x ∈ l
    · simpa [assign,seen,insert_eq_of_mem (List.mem_toFinset.mpr seen)] using
        (show Assigned s f k l.toFinset m from ⟨bound,compatible⟩)
    · let L := active s f A (s x)
      let free := range k \ L.image m
      have fresh : x ∉ A := by simpa [A] using seen
      have xLive := proper x List.mem_cons_self
      have all : active s f (x :: l).toFinset (s x) = insert x L := by
        ext j; simp only [memActive,L,List.toFinset_cons,mem_insert]; by_cases eq : j = x
        · subst j; simp [xLive]
        · simp [eq,A]
      have room := fit (s x); rw [all,card_insert_of_notMem (show x ∉ L from
        fun h => fresh (memActive.mp h).1)] at room
      have non : free.Nonempty := by
        by_contra bad
        have subset : range k ⊆ L.image m := by
          intro j hj; by_contra absent; exact bad ⟨j,mem_sdiff.mpr ⟨hj,absent⟩⟩
        have le := (card_le_card subset).trans card_image_le
        rw [card_range] at le; omega
      let c := free.min' non
      have hc : c ∈ free := min'_mem _ _
      obtain ⟨ck,unused⟩ := mem_sdiff.mp hc
      have eval : assign s f k (x :: l) = Function.update m x c := by
        simp only [assign,seen,↓reduceIte]; change Function.update m x _ = _
        rw [dite_eq_left non]
      have easy (j) (hj : j ∈ A) (color : m j = c) : TimeM.IntervalCompatible s f j x := by
        apply Or.inl; by_contra! later
        have alive : j ∈ L := memActive.mpr ⟨hj,
          (List.pairwise_cons.mp ord).1 _ (List.mem_toFinset.mp hj),later⟩
        exact unused (color ▸ mem_image_of_mem m alive)
      rw [eval,List.toFinset_cons]; refine ⟨?_,?_⟩
      · intro j hj; rcases mem_insert.mp hj with rfl | hj
        · simpa [Function.update] using mem_range.mp ck
        · have ne : j ≠ x := fun h => fresh (h ▸ hj)
          simpa [Function.update_of_ne ne] using bound j hj
      · intro i hi j hj ne colors
        by_cases ei : i = x
        · subst i
          have oldJ : j ∈ A := (mem_insert.mp hj).resolve_left ne.symm
          exact (easy j oldJ (by simpa [Function.update_of_ne ne.symm] using colors.symm)).symm
        · have oldI : i ∈ A := (mem_insert.mp hi).resolve_left ei
          by_cases ej : j = x
          · subst j; exact easy i oldI (by simpa [Function.update_of_ne ei] using colors)
          · have oldJ : j ∈ A := (mem_insert.mp hj).resolve_left ej
            exact compatible _ oldI _ oldJ ne (by
              simpa only [Function.update_of_ne ei, Function.update_of_ne ej] using colors)

/-- **For proper intervals `s j < f j`, depth at most `k` is equivalent to assignment on `k`
identical machines.** This equivalence concerns a fixed subfamily, independently of the
selection algorithm.
The constructive direction colors in start order, releasing a machine at the finish
endpoint. No distinctness of endpoints is required.

Source: Gawrychowski and Pokorski, [§3, p. 8](https://arxiv.org/pdf/2203.14310v2#page=8), for
the machine-assignment model. The depth equivalence with half-open endpoints is proved here. -/
theorem fits_iff_exists_assigned (s f : J → T) (k : ℕ) (A : Finset J)
    (proper : ∀ j ∈ A, s j < f j) : Fits s f k A ↔ ∃ m, Assigned s f k A m := by
  constructor
  · intro fit
    let l := A.toList.mergeSort fun i j => decide (s i ≤ s j)
    have mem (i : J) : i ∈ l.reverse ↔ i ∈ A :=
      List.mem_reverse.trans ((List.mergeSort_perm A.toList _).mem_iff.trans mem_toList)
    have eq : l.reverse.toFinset = A := by ext i; exact List.mem_toFinset.trans (mem i)
    have result := assign_spec s f k l.reverse (List.pairwise_reverse.mpr (by_start s A.toList))
      (fun j hj => proper j ((mem j).mp hj)) (eq ▸ fit)
    exact ⟨_,eq ▸ result⟩
  · rintro ⟨_,legal⟩; exact legal.fits

/-- **Select and assign maximum-cardinality intervals on `k` identical machines.** Return
a finite set of identifiers together with a machine function, sorting the retained
input by start time for the assignment pass. Only its values on the returned set are used.
For proper intervals `s j < f j` those values are machine indices below `k`.

Source: Gawrychowski and Pokorski, [§1 and §3](https://arxiv.org/pdf/2203.14310v2#page=8), for
the objective. The deletion sweep and separate assignment pass are verified here. -/
def schedule (s f : J → T) (k : ℕ) (jobs : List J) : Finset J × (J → ℕ) :=
  let P := select s f k jobs
  let ordered := (jobs.filter fun j => j ∈ P).mergeSort (fun i j => decide (s i ≤ s j))
  (P, assign s f k ordered.reverse)

/-- **The assigned selection is feasible and globally largest.** With nonempty half-open
intervals the output gives an actual machine index for every selected job. Its size
is the greatest cardinality of any input subfamily admitting a compatible assignment;
no eligibility restrictions distinguish the machines.

Source: Gawrychowski and Pokorski, [§3, p. 8](https://arxiv.org/pdf/2203.14310v2#page=8), for
the maximum-cardinality problem. The precise start-order sweep is proved here. -/
theorem schedule_spec (s f : J → T) (k : ℕ) (jobs : List J) (proper : ∀ i ∈ jobs, s i < f i) :
    let out := schedule s f k jobs
    out.1 ⊆ jobs.toFinset ∧ Assigned s f k out.1 out.2 ∧ IsGreatest
      {n : ℕ | ∃ Q ⊆ jobs.toFinset, ∃ m, Assigned s f k Q m ∧ Q.card = n} out.1.card := by
  let P := select s f k jobs
  let input := jobs.filter fun j => j ∈ P
  let ordered := input.mergeSort (fun i j => decide (s i ≤ s j))
  obtain ⟨sub,fit,best⟩ := select_spec s f k jobs
  have mem (i : J) : i ∈ ordered.reverse ↔ i ∈ P := by
    simp only [List.mem_reverse]; rw [(List.mergeSort_perm input _).mem_iff]
    simp only [input,List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨List.mem_toFinset.mp (sub h),h⟩⟩
  have eq : ordered.reverse.toFinset = P := by ext i; exact List.mem_toFinset.trans (mem i)
  have a := assign_spec s f k ordered.reverse ((List.pairwise_reverse.mpr (by_start s input)))
    (fun i hi => proper _ (List.mem_toFinset.mp (sub ((mem i).mp hi)))) (eq ▸ fit)
  rw [eq] at a
  exact ⟨sub,a,⟨⟨P,sub,_,a,rfl⟩,fun _ ⟨Q,hQ,m,ok,sz⟩ => sz ▸ best Q hQ ok.fits⟩⟩

open MetaMathlibExt.Complexity.NPComplete.FixedIntervalSchedulingEligibleMachines in
/-- **Decision threshold for the unrestricted unit-weight eligible-machines model.**
In the existing fixed-interval scheduling predicate, assume each job has weight one,
positive duration and eligibility for every machine. Its threshold is feasible exactly
when the computed selection has at least that many jobs. The jobs are identified by
list position, so identical records still count separately.

Source: Gawrychowski and Pokorski, [§1, p. 2](https://arxiv.org/pdf/2203.14310v2#page=2), for
the unit-weight identical-machine objective. The link to the decision predicate is proved here. -/
theorem unit_eligible_iff (k W : ℕ) (records : List Job)
    (proper : ∀ j : Fin records.length, (records.get j).1 < (records.get j).2.1)
    (unit : ∀ j : Fin records.length, (records.get j).2.2.1 = 1)
    (all : ∀ j : Fin records.length, ∀ i : Fin k, i.val ∈ (records.get j).2.2.2) :
    FixedIntervalSchedulingEligibleMachinesFeasible (k,records,W) ↔
      W ≤ (select (fun j => (records.get j).1) (fun j => (records.get j).2.1) k
        (List.finRange records.length)).card := by
  classical
  let s (j : Fin records.length) := (records.get j).1
  let f (j : Fin records.length) := (records.get j).2.1
  let input := List.finRange records.length
  let P := select s f k input
  have ⟨sub, assigned, best⟩ := schedule_spec s f k input (fun j _ => proper j)
  have noConflict (i j : Fin records.length) :
      ¬Conflict (records.get i) (records.get j) ↔ TimeM.IntervalCompatible s f i j := by
    simp only [Conflict,TimeM.IntervalCompatible,s,f,not_and_or,not_lt,or_comm]
  change _ ↔ W ≤ P.card
  constructor
  · rintro ⟨σ,_,conflicts,enough⟩
    let Q := univ.filter (fun j : Fin records.length => (σ j).isSome)
    let m (j : Fin records.length) := ((σ j).map Fin.val).getD k
    have get {j : Fin records.length} (h : j ∈ Q) : ∃ i : Fin k, σ j = some i ∧ m j = i.val := by
      obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp (mem_filter.mp h).2
      exact ⟨i,hi,by simp [m,hi]⟩
    have feasible : Assigned s f k Q m := by
      refine ⟨?_,?_⟩
      · intro j hj; obtain ⟨i,_,h⟩ := get hj; rw [h]; exact i.isLt
      · intro i hi j hj ne eq
        obtain ⟨a,ha,ea⟩ := get hi; obtain ⟨b,hb,eb⟩ := get hj
        have ab : a = b := Fin.ext (ea.symm.trans (eq.trans eb)); subst b
        exact (noConflict _ _).mp (conflicts i j ne a ha hb)
    have subQ : Q ⊆ input.toFinset := fun j _ => List.mem_toFinset.mpr (List.mem_finRange j)
    have le : W ≤ Q.card := by simpa only [unit,sum_const,smul_eq_mul,mul_one] using enough
    exact le.trans (best.2 (show Q.card ∈ _ from ⟨Q,subQ,m,feasible,rfl⟩))
  · intro enough
    let m := (schedule s f k input).2
    have ok : Assigned s f k P m := assigned
    let σ (j : Fin records.length) : Option (Fin k) :=
      if h : j ∈ P then some ⟨m j, ok.1 j h⟩ else none
    refine ⟨σ,fun j i _ => all j i,?_,?_⟩
    · intro i j ne v hi hj
      by_cases inI : i ∈ P <;> by_cases inJ : j ∈ P <;>
        simp only [σ,inI,inJ,↓reduceDIte, Option.some.injEq,reduceCtorEq] at hi hj
      exact (noConflict _ _).mpr (ok.2 _ inI _ inJ ne (by
        exact (congrArg Fin.val hi).trans (congrArg Fin.val hj).symm))
    · have eq : (univ.filter (fun j : Fin records.length => (σ j).isSome)) = P := by
        ext j; by_cases h : j ∈ P <;> simp [σ,h]
      simpa only [unit,sum_const,smul_eq_mul,mul_one,eq] using enough

end Cslib.Algorithms.Lean.IntervalSelection
