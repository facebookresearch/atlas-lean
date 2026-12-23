/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# OPEN SHOP O|p_ij=1;r_i|ΣU_i is NP-complete

Source:
S. A. Kravchenko, "On the complexity of minimizing the number of late jobs in unit time open
shop", Discrete Applied Mathematics 100 (2000), 127-132, doi:10.1016/S0166-218X(99)00202-4 (the
full text was not available); recorded as strongly NP-hard (a minimal NP-hard problem) in
P. Brucker and S. Knust, *Complexity results for scheduling problems*, classes "Open-shop
problems without preemption" and "Open-shop problems with transportation delays" (University of
Osnabrück, http://www.mathematik.uni-osnabrueck.de/research/OR/class/), problem
`O|p_ij=1;r_i|ΣU_i`, credited to Kravchenko (1999).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Combinatorics.SimpleGraph.EdgeColoring

/-!
# OPEN SHOP O|p_ij=1;r_i|ΣU_i is NP-complete

INSTANCE: an open shop with `m` machines `M_1, …, M_m` (`m` part of the input) and jobs
`1, …, n`, each consisting of `m` operations of unit length, `O_ij` processed on `M_j`, in any
order but no two at the same time; each machine processes at most one operation at a time; for
each job `i` a release date `r_i ∈ ℤ₀⁺` (no operation of `i` starts before `r_i`) and a due date
`d_i ∈ ℤ₀⁺`; a bound `K`. QUESTION: is there a schedule in which at most `K` jobs are late, a job
`i` being late when its completion time `C_i` (that of its last operation) exceeds `d_i`?

This is Brucker and Knust's `O|p_ij=1;r_i|ΣU_i`, listed as minimal strongly NP-hard and credited
to Kravchenko. Each job is listed with its processing times, all `1` (one per machine, so the
input lists all `n · m` operations, as in `UnitOpenShopOutTreeMaxLatenessDefs`), its release
date and its due date; `WellFormed` requires `m ≥ 1` and unit jobs
(`UnitFlowShopPrecedenceMakespan.UnitJobs`). A schedule gives operation `O_jk` the start time
`σ k j ∈ ℕ` and is `UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule` with no precedence
arcs: the operations on one machine, and the operations of one job, start at pairwise different
times, i.e. do not overlap. Integer start times lose nothing: rounding every start time of a
feasible schedule down keeps unit operations that did not overlap apart, keeps every operation
at or after its integer release date, and completes no operation later. Job `j` is late when
some operation of `j` completes after `d_j`. Binary encoding of all numbers. Membership in NP:
the `n · m` start times are a certificate (some optimal schedule starts every operation before
`max_j r_j + n · m`).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobsMemNP`. This module proves the
polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`); the reduction is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobs

open Finset
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan (UnitJobs Prec)
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopOutTreeMaxLateness
  (IsUnitOpenShopSchedule)
open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

/-! ### Slot assignments -/

/-- Slot sets of size `m` with at most `m` jobs per slot give a unit open-shop schedule running
each job in its slot set. -/
private theorem exists_schedule_of_slots {m n : ℕ} (S : Fin n → Finset ℕ)
    (hcard : ∀ j, (S j).card = m)
    (hload : ∀ t, (Finset.univ.filter fun j => t ∈ S j).card ≤ m) :
    ∃ σ : Fin m → Fin n → ℕ, IsUnitOpenShopSchedule m n [] σ ∧ ∀ k j, σ k j ∈ S j := by
  classical
  let T : Finset ℕ := Finset.univ.biUnion S
  let E := {p : Fin n × T // (p.2 : ℕ) ∈ S p.1}
  have memT : ∀ j, ∀ t ∈ S j, t ∈ T := fun j t ht =>
    Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ht⟩
  obtain ⟨C, hCL, hCR⟩ :=
    MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted.multigraph_bounded_color m
      (Fin n) T E (fun e => e.1.1) (fun e => e.1.2)
      (fun j => by
        rw [← hcard j]
        refine Finset.card_le_card_of_injOn (fun e => (e.1.2 : ℕ)) ?_ ?_
        · intro e he
          have he' : e.1.1 = j := (Finset.mem_filter.mp he).2
          rw [← he']
          exact e.2
        · intro e₁ he₁ e₂ he₂ h
          have h₁ := (Finset.mem_filter.mp he₁).2
          have h₂ := (Finset.mem_filter.mp he₂).2
          apply Subtype.ext
          apply Prod.ext (h₁.trans h₂.symm)
          exact Subtype.ext h)
      (fun t => by
        refine le_trans ?_ (hload t)
        refine Finset.card_le_card_of_injOn (fun e => e.1.1) ?_ ?_
        · intro e he
          have he' := (Finset.mem_filter.mp he).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have := e.2
          rw [he'] at this
          exact this
        · intro e₁ he₁ e₂ he₂ h
          have h₁ := (Finset.mem_filter.mp he₁).2
          have h₂ := (Finset.mem_filter.mp he₂).2
          apply Subtype.ext
          exact Prod.ext h (h₁.trans h₂.symm))
  have surj : ∀ j (k : Fin m), ∃ t, ∃ h : t ∈ S j, C ⟨(j, ⟨t, memT j t h⟩), h⟩ = k := by
    intro j
    let φ : S j → Fin m := fun t => C ⟨(j, ⟨t.1, memT j t.1 t.2⟩), t.2⟩
    have inj : Function.Injective φ := by
      intro t₁ t₂ h
      have := hCL ⟨(j, ⟨t₁.1, memT j t₁.1 t₁.2⟩), t₁.2⟩ ⟨(j, ⟨t₂.1, memT j t₂.1 t₂.2⟩), t₂.2⟩
        rfl h
      have := congrArg (fun e : E => (e.1.2 : ℕ)) this
      exact Subtype.ext this
    have bij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨inj, by simp [hcard j]⟩
    intro k
    obtain ⟨t, ht⟩ := bij.2 k
    exact ⟨t.1, t.2, ht⟩
  choose σ hσS hσC using surj
  refine ⟨fun k j => σ j k, ⟨?_, ?_, ?_⟩, fun k j => hσS j k⟩
  · intro k j₁ j₂ h
    have := hCR ⟨(j₁, ⟨σ j₁ k, memT _ _ (hσS j₁ k)⟩), hσS j₁ k⟩
      ⟨(j₂, ⟨σ j₂ k, memT _ _ (hσS j₂ k)⟩), hσS j₂ k⟩
      (Subtype.ext h) ((hσC j₁ k).trans (hσC j₂ k).symm)
    exact congrArg (fun e : E => e.1.1) this
  · intro j k₁ k₂ h
    have h' : (⟨(j, ⟨σ j k₁, memT _ _ (hσS j k₁)⟩), hσS j k₁⟩ : E) =
        ⟨(j, ⟨σ j k₂, memT _ _ (hσS j k₂)⟩), hσS j k₂⟩ :=
      Subtype.ext (Prod.ext rfl (Subtype.ext h))
    have := congrArg C h'
    rw [hσC, hσC] at this
    exact this
  · intro i j hij
    exact absurd hij (by simp [Prec])

/-- A unit open-shop schedule gives each job `m` distinct slots and each slot at most `m`
operations. -/
private theorem slots_of_schedule {m n : ℕ} {A : List (ℕ × ℕ)} {σ : Fin m → Fin n → ℕ}
    (hσ : IsUnitOpenShopSchedule m n A σ) :
    (∀ j, (Finset.univ.image fun k => σ k j).card = m) ∧
      ∀ t, (Finset.univ.filter fun j => t ∈ Finset.univ.image fun k => σ k j).card ≤ m := by
  classical
  refine ⟨fun j => ?_, fun t => ?_⟩
  · rw [Finset.card_image_of_injective _ (hσ.2.1 j)]
    simp
  · have := Finset.card_le_card_of_forall_subsingleton (fun j (k : Fin m) => σ k j = t)
      (s := Finset.univ.filter fun j => t ∈ Finset.univ.image fun k => σ k j)
      (t := (Finset.univ : Finset (Fin m)))
      (fun j hj => by
        obtain ⟨k, -, hk⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
        exact ⟨k, Finset.mem_univ _, hk⟩)
      (fun k _ j₁ hj₁ j₂ hj₂ => hσ.1 k (hj₁.2.trans hj₂.2.symm))
    simpa using this

/-- Feasibility in slot form: each job gets `m` slots, none before its release date, at most `m`
jobs share a slot, and at most `K` jobs use a slot at or after their due date. -/
private theorem feasible_iff_slots (i : UnitOpenShopReleaseLateJobsInstance) :
    UnitOpenShopReleaseLateJobsFeasible i ↔
      ∃ S : Fin i.2.1.length → Finset ℕ, (∀ j, (S j).card = i.1) ∧
        (∀ t, (Finset.univ.filter fun j => t ∈ S j).card ≤ i.1) ∧
        (∀ j, ∀ t ∈ S j, releaseDate i j ≤ t) ∧
        (Finset.univ.filter fun j => ∃ t ∈ S j, dueDate i j < t + 1).card ≤ i.2.2 := by
  classical
  constructor
  · rintro ⟨σ, hσ, hr, hK⟩
    obtain ⟨hcard, hload⟩ := slots_of_schedule hσ
    refine ⟨fun j => Finset.univ.image fun k => σ k j, hcard, hload, ?_, ?_⟩
    · intro j t ht
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ht
      exact hr k j
    · refine le_of_eq_of_le (congrArg Finset.card ?_) hK
      ext j
      simp
  · rintro ⟨S, hcard, hload, hr, hK⟩
    obtain ⟨σ, hσ, hmem⟩ := exists_schedule_of_slots S hcard hload
    refine ⟨σ, hσ, fun k j => hr j _ (hmem k j), le_trans (Finset.card_le_card ?_) hK⟩
    intro j hj
    obtain ⟨hu, k, hk⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hu, σ k j, hmem k j, hk⟩

/-- Feasibility from slot sets for the jobs of a set `A`, all on time: each has `m` slots inside
its window, at most `m` of them share a slot, and at most `K` jobs lie outside `A`. The other jobs
run one after another, later than every slot in use and every release date. -/
private theorem feasible_of_onTime (i : UnitOpenShopReleaseLateJobsInstance)
    (A : Finset (Fin i.2.1.length)) (S : Fin i.2.1.length → Finset ℕ)
    (hcard : ∀ j ∈ A, #(S j) = i.1) (hload : ∀ t, #{j ∈ A | t ∈ S j} ≤ i.1)
    (hwin : ∀ j ∈ A, ∀ t ∈ S j, releaseDate i j ≤ t ∧ t < dueDate i j) (hK : #Aᶜ ≤ i.2.2) :
    UnitOpenShopReleaseLateJobsFeasible i := by
  classical
  obtain ⟨T, hT⟩ := (univ.biUnion S ∪ univ.image (releaseDate i)).exists_le
  have h1 : ∀ j, ∀ t ∈ S j, t ≤ T := fun j t ht =>
    hT t (mem_union_left _ (mem_biUnion.mpr ⟨j, mem_univ _, ht⟩))
  have h2 : ∀ j, releaseDate i j ≤ T := fun j =>
    hT _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  let S' : Fin i.2.1.length → Finset ℕ := fun j =>
    if j ∈ A then S j else Ico (T + 1 + i.1 * j) (T + 1 + i.1 * j + i.1)
  have hA : ∀ j ∈ A, S' j = S j := fun j hj => ite_eq_left hj
  have hA' : ∀ j ∉ A, S' j = Ico (T + 1 + i.1 * j) (T + 1 + i.1 * j + i.1) :=
    fun j hj => ite_eq_right hj
  refine (feasible_iff_slots i).mpr ⟨S', fun j => ?_, fun t => ?_, fun j t ht => ?_, ?_⟩
  · by_cases hj : j ∈ A
    · rw [hA j hj, hcard j hj]
    · rw [hA' j hj, Nat.card_Ico, Nat.add_sub_cancel_left]
  · by_cases ht : t ≤ T
    · refine (card_le_card fun j hj => ?_).trans (hload t)
      have hj := (mem_filter.mp hj).2
      by_cases h : j ∈ A
      · exact mem_filter.mpr ⟨h, hA j h ▸ hj⟩
      · rw [hA' j h, mem_Ico] at hj
        omega
    · have hb : ∀ j, t ∈ S' j → T + 1 + i.1 * j ≤ t ∧ t < T + 1 + i.1 * j + i.1 := fun j hj => by
        by_cases h : j ∈ A
        · exact absurd (h1 j t (hA j h ▸ hj)) ht
        · exact mem_Ico.mp (hA' j h ▸ hj)
      have hlt : ∀ a b : ℕ, a < b → i.1 * a + i.1 ≤ i.1 * b := fun a b h => by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
      rcases Nat.eq_zero_or_pos i.1 with hm | hm
      · refine (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ hj => ?_)).trans_le
          (Nat.zero_le _)
        have := hb j hj
        omega
      · refine (card_le_one.mpr fun a ha b hb' => ?_).trans hm
        have h3 := hb a (mem_filter.mp ha).2
        have h4 := hb b (mem_filter.mp hb').2
        rcases Nat.lt_trichotomy a b with h | h | h
        · have := hlt _ _ h; omega
        · exact Fin.ext h
        · have := hlt _ _ h; omega
  · by_cases hj : j ∈ A
    · exact (hwin j hj t (hA j hj ▸ ht)).1
    · rw [hA' j hj, mem_Ico] at ht
      have := h2 j
      omega
  · refine (card_le_card fun j hj => ?_).trans hK
    obtain ⟨-, t, ht, hd⟩ := mem_filter.mp hj
    rw [mem_compl]
    intro hj'
    have := (hwin j hj' t (hA j hj' ▸ ht)).2
    omega

/-! ### The scheduling instance of a packing instance

The packing instance has `p` bins of sum `B` and a list `as` of `N` items. -/

section Construction

variable (p B : ℕ) (as : List ℕ)

/-- Added to every item, so that a bin of the lifted target holds four items. -/
private def lift : ℕ := as.sum + 1

/-- The lifted target of a bin. -/
private def target : ℕ := B + 4 * lift as

/-- The sum of the lifted items from the `i`-th on. -/
private def phase (i : ℕ) : ℕ := (as.drop i).sum + (as.length - i) * lift as

/-- The number `m` of machines, which is also the length of a day: day `n` starts at slot `n * m`.
Its last `phase as 0` slots split into one block per item, the block of item `i` running from
`phase i` to `phase (i + 1)` slots before the end of the day. The other slots of the day are
free. -/
private def mach : ℕ := 2 * phase as 0 + target B as + as.length + 2 * p

/-- The lengths `hole 1` and `hole 0` of the two holes of a zone. Zone `k` stands for bin `k` and
takes the days `2 k + 1` and `2 k + 2`, with one hole each. -/
private def hole (b : ℕ) : ℕ := (mach p B as - target B as + b) / 2

/-- The kinds of jobs: the early version `u i t` and the late version `s i t` of item `i`, the meter
of zone `k`, and the background job `bg n ρ`. -/
private inductive Tag
  | u (i t : ℕ)
  | s (i t : ℕ)
  | meter (k : ℕ)
  | bg (n ρ : ℕ)

/-- The versions of the items, or track jobs, are of sort `0`, background jobs of sort `1` and
meters of sort `2`. Only the meters have slack: the windows of the other jobs have length `m`. -/
private def Tag.sort : Tag → ℕ
  | .meter _ => 2
  | .bg _ _ => 1
  | _ => 0

/-- Starting day and offset within that day of a job without slack. -/
private def start : Tag → ℕ × ℕ
  | .u i t => (t, mach p B as - phase as i)
  | .s i t => (t + 1, mach p B as - phase as (i + 1))
  | .bg n ρ => (n, ρ + 1)
  | .meter _ => (0, 0)

/-- Release and due date of a job. -/
private def window : Tag → ℕ × ℕ
  | .meter k => ((2 * k + 1) * mach p B as, (2 * k + 3) * mach p B as - phase as 0)
  | g => ((start p B as g).1 * mach p B as + (start p B as g).2,
      (start p B as g).1 * mach p B as + (start p B as g).2 + mach p B as)

/-- A chain of background jobs, one per day, with a hole of length `ℓ` in day `K`. -/
private def lane (K ℓ : ℕ) : List Tag :=
  (List.range (2 * p + 2)).map fun n => .bg n (if n < K then 0 else ℓ)

/-- The jobs: `2 p` early and `2 p` late versions of each item, the meters, background lanes
without a hole, and two lanes with a hole for each zone. -/
private def tags : List Tag :=
  ((List.range as.length).flatMap fun i =>
    (List.range (2 * p)).map (.u i) ++ (List.range (2 * p)).map (.s i)) ++
  (List.range p).map .meter ++
  ((List.range (mach p B as - as.length - 2 * p)).flatMap fun _ => lane p 0 0) ++
  (List.range p).flatMap fun k =>
    lane p (2 * k + 1) (hole p B as 1) ++ lane p (2 * k + 2) (hole p B as 0)

/-- The instance. The bound on late jobs allows, for each item, all but `2 p + 1` of its `4 p`
versions to be late. -/
private def sched : UnitOpenShopReleaseLateJobsInstance :=
  (mach p B as, (tags p B as).map fun g => (List.replicate (mach p B as) 1, window p B as g),
    as.length * (2 * p - 1))

/-- The kind of the job at a position. -/
private def tagAt (j : Fin (sched p B as).2.1.length) : Tag :=
  (tags p B as).get (j.cast (by simp [sched]))

/-- The day whose slot `δ` lies in the window of a job without slack. -/
private def day (δ : ℕ) (g : Tag) : ℕ :=
  if (start p B as g).2 ≤ δ then (start p B as g).1 else (start p B as g).1 + 1

end Construction

section Facts

variable (p B : ℕ) (as : List ℕ)

private theorem mach_facts : hole p B as 1 + phase as 0 + 1 < mach p B as ∧
    hole p B as 0 ≤ hole p B as 1 ∧
    hole p B as 1 + hole p B as 0 + target B as = mach p B as ∧
      as.length + 2 * p ≤ mach p B as := by
  simp only [hole, mach, target, lift]
  omega

private theorem phase_anti {i j : ℕ} (h : i ≤ j) : phase as j ≤ phase as i := by
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (by omega))
  have := List.sum_take_add_sum_drop (as.drop i) (j - i)
  rw [List.drop_drop, Nat.add_sub_cancel' h] at this
  omega

private theorem phase_succ {i : ℕ} (hi : i < as.length) :
    phase as i = as.getD i 0 + lift as + phase as (i + 1) := by
  simp only [phase]
  rw [List.drop_eq_getElem_cons hi, List.sum_cons, List.getD_eq_getElem _ _ hi,
    show as.length - i = as.length - (i + 1) + 1 by omega, Nat.succ_mul]
  omega

private theorem phase_length : phase as as.length = 0 := by simp [phase]

/-- The instance is well formed. -/
private theorem sched_wellFormed : WellFormed (sched p B as) := by
  refine ⟨by simp only [sched, mach, target, lift]; omega, fun job hj => ?_⟩
  simp only [sched, List.map_map, List.mem_map, Function.comp_apply] at hj
  obtain ⟨g, -, rfl⟩ := hj
  exact ⟨List.length_replicate, fun x hx => List.eq_of_mem_replicate hx⟩

private theorem dates (j : Fin (sched p B as).2.1.length) :
    releaseDate (sched p B as) j = (window p B as (tagAt p B as j)).1 ∧
      dueDate (sched p B as) j = (window p B as (tagAt p B as j)).2 := by
  have h : (sched p B as).2.1.get j =
      (List.replicate (mach p B as) 1, window p B as (tagAt p B as j)) := List.getElem_map ..
  exact ⟨congrArg (·.2.1) h, congrArg (·.2.2) h⟩

private theorem day_u (i t δ : ℕ) : day p B as δ (.u i t) =
    if mach p B as - phase as i ≤ δ then t else t + 1 := rfl

private theorem day_s (i t δ : ℕ) : day p B as δ (.s i t) =
    if mach p B as - phase as (i + 1) ≤ δ then t + 1 else t + 2 := rfl

private theorem day_bg (n ρ δ : ℕ) : day p B as δ (.bg n ρ) = if ρ + 1 ≤ δ then n else n + 1 := rfl

/-! #### Counting jobs -/

private theorem countP_eq_sum {α : Type*} (P : α → Bool) (l : List α) :
    l.countP P = (l.map fun x => if P x then 1 else 0).sum := by
  induction l <;> grind

private theorem sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl

/-- Counting jobs by kind. -/
private theorem countP_tags (f : Tag → Bool) : (tags p B as).countP f =
    ∑ i ∈ range as.length, ((List.range (2 * p)).countP (fun t => f (.u i t)) +
      (List.range (2 * p)).countP fun t => f (.s i t)) +
    (List.range p).countP (fun k => f (.meter k)) +
    (mach p B as - as.length - 2 * p) * (lane p 0 0).countP f +
    ∑ k ∈ range p, ((lane p (2 * k + 1) (hole p B as 1)).countP f +
      (lane p (2 * k + 2) (hole p B as 0)).countP f) := by
  simp only [tags, List.countP_append, List.countP_flatMap, List.countP_map, sum_map_range,
    Function.comp_def, sum_const, card_range, smul_eq_mul]

private theorem card_tagAt (f : Tag → Bool) : #{j | f (tagAt p B as j) = true} =
    (tags p B as).countP f := by
  have h := List.countP_ofFn (tags p B as).get f
  rw [List.ofFn_get] at h
  rw [h]
  exact card_equiv (finCongr (by simp [sched])) fun j => by
    simp only [mem_filter, mem_univ, true_and]; rfl

private theorem tagAt_mem (j : Fin (sched p B as).2.1.length) : tagAt p B as j ∈ tags p B as :=
  List.get_mem _ _

private theorem one_le_countP {Q : ℕ} {P : ℕ → Bool} (t : ℕ) (ht : t < Q) (hP : P t = true) :
    1 ≤ (List.range Q).countP P :=
  List.countP_pos_iff.mpr ⟨t, List.mem_range.mpr ht, hP⟩

/-- A test that only `a` can pass, and only if `c` holds, is passed at most once, and never when
`c` fails. -/
private theorem countP_le_ite {Q : ℕ} {P : ℕ → Bool} {c : Prop} [Decidable c] (a : ℕ)
    (h : ∀ t, P t = true → t = a ∧ c) : (List.range Q).countP P ≤ if c then 1 else 0 := by
  by_cases hc : c
  · rw [ite_eq_left hc]
    refine (List.countP_mono_left (q := (· == a)) fun t _ ht => by simp [(h t ht).1]).trans ?_
    exact List.nodup_iff_count_le_one.mp List.nodup_range a
  · rw [ite_eq_right hc, Nat.le_zero, List.countP_eq_zero]
    exact fun t _ ht => hc (h t ht).2

/-! #### Windows by day and offset -/

/-- The jobs without slack start between the slots `1` and `m` of their day, background jobs at
slot `hole 1 + 1` at the latest and versions of items at slot `m - phase 0` at the earliest. -/
private theorem start_of_mem {g : Tag} (hg : g ∈ tags p B as) (hs : g.sort < 2) :
    1 ≤ (start p B as g).2 ∧ (start p B as g).2 ≤ mach p B as ∧
      (g.sort = 1 → (start p B as g).2 ≤ hole p B as 1 + 1) ∧
      (g.sort = 0 → mach p B as - phase as 0 ≤ (start p B as g).2) := by
  obtain ⟨h1, h2, h3, h4⟩ := mach_facts p B as
  cases g with
  | u i t => have := phase_anti as (Nat.zero_le i); simp only [start, Tag.sort]; omega
  | s i t => have := phase_anti as (Nat.zero_le (i + 1)); simp only [start, Tag.sort]; omega
  | meter k => simp [Tag.sort] at hs
  | bg n ρ =>
    have : ρ ≤ hole p B as 1 := by
      simp only [tags, lane, List.mem_append, List.mem_flatMap, List.mem_map, reduceCtorEq,
        and_false, exists_false, or_false, false_or, Tag.bg.injEq] at hg
      rcases hg with ⟨_, -, n, -, -, h⟩ | ⟨k, -, ⟨n, -, -, h⟩ | ⟨n, -, -, h⟩⟩ <;>
        split_ifs at h <;> omega
    simp only [start, Tag.sort]
    omega

/-- The window of a job without slack contains the slot `δ` of day `day δ`, and of no other day. -/
private theorem mem_window {g : Tag} (hs : g.sort < 2) (h1 : 1 ≤ (start p B as g).2)
    (h2 : (start p B as g).2 ≤ mach p B as) (n : ℕ) {δ : ℕ} (hδ : δ < mach p B as) :
    n * mach p B as + δ ∈ Ico (window p B as g).1 (window p B as g).2 ↔ day p B as δ g = n := by
  have hw : window p B as g = ((start p B as g).1 * mach p B as + (start p B as g).2,
      (start p B as g).1 * mach p B as + (start p B as g).2 + mach p B as) := by
    cases g <;> first | rfl | simp [Tag.sort] at hs
  rw [hw, mem_Ico, day]
  generalize (start p B as g).1 = d
  generalize (start p B as g).2 = o at *
  generalize mach p B as = m at *
  have key : ∀ a b, a < b → a * m + m ≤ b * m := fun a b h => by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
  rcases Nat.lt_trichotomy n d with h | rfl | h
  · have := key _ _ h
    split_ifs <;> constructor <;> intro <;> omega
  · split_ifs <;> constructor <;> intro <;> omega
  · rcases Nat.lt_or_ge (d + 1) n with h' | h'
    · have := key _ _ h'
      rw [Nat.succ_mul] at this
      split_ifs <;> constructor <;> intro <;> omega
    · obtain rfl : n = d + 1 := by omega
      rw [Nat.succ_mul]
      split_ifs <;> constructor <;> intro <;> omega

/-- The slot `δ` of day `n` lies in a hole. -/
private def InHole (n δ : ℕ) : Prop := ∃ k < p, (n = 2 * k + 1 ∧ 1 ≤ δ ∧ δ ≤ hole p B as 1) ∨
  (n = 2 * k + 2 ∧ 1 ≤ δ ∧ δ ≤ hole p B as 0)

/-- The windows of a lane contain every slot of the days `1, …, 2 p + 1` outside its hole. -/
private theorem lane_ge {K ℓ n δ : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2 * p + 1)
    (hh : ¬(n = K ∧ 1 ≤ δ ∧ δ ≤ ℓ)) :
    1 ≤ (lane p K ℓ).countP fun g => g.sort == 1 && day p B as δ g == n := by
  rw [lane, List.countP_map]
  by_cases h : (if n < K then 0 else ℓ) + 1 ≤ δ
  · refine one_le_countP n (by omega) ?_
    simp [Tag.sort, day, start, h]
  · refine one_le_countP (n - 1) (by omega) ?_
    simp only [Function.comp_apply, Tag.sort, day, start, beq_self_eq_true, Bool.true_and,
      beq_iff_eq]
    split_ifs at * <;> omega

/-- Outside the holes, the windows of at least `m - N` background jobs contain each slot of the
days `1, …, 2 p + 1`. -/
private theorem bg_ge {n δ : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2 * p + 1) (hh : ¬InHole p B as n δ) :
    mach p B as - as.length ≤
      (tags p B as).countP fun g => g.sort == 1 && day p B as δ g == n := by
  have h4 := (mach_facts p B as).2.2.2
  have hs : p * 2 ≤ ∑ k ∈ range p, ((lane p (2 * k + 1) (hole p B as 1)).countP
      (fun g => g.sort == 1 && day p B as δ g == n) +
      (lane p (2 * k + 2) (hole p B as 0)).countP
        (fun g => g.sort == 1 && day p B as δ g == n)) := by
    refine le_of_eq_of_le (by simp) (sum_le_sum (f := fun _ => 2) fun k hk => ?_)
    rw [mem_range] at hk
    exact Nat.add_le_add (lane_ge p B as h1 h2 fun h => hh ⟨k, hk, Or.inl h⟩)
      (lane_ge p B as h1 h2 fun h => hh ⟨k, hk, Or.inr h⟩)
  have hf := Nat.mul_le_mul_left (mach p B as - as.length - 2 * p)
    (lane_ge p B as (K := 0) (ℓ := 0) (δ := δ) h1 h2 (by omega))
  rw [countP_tags]
  omega

end Facts

/-! ### The schedule of a packing -/

section Forward

variable (p B : ℕ) (as : List ℕ) (bin : ℕ → ℕ)

/-- The jobs that are on time: item `i` runs in its early version until day `2 * bin i` and in its
late version from then on. -/
private def onTime : Tag → Bool
  | .u i t => t ≤ 2 * bin i
  | .s i t => 2 * bin i ≤ t
  | _ => true

/-- The slots left free by item `i` when it changes version. -/
private def gap (i : ℕ) : Finset ℕ :=
  Ico ((2 * bin i + 1) * mach p B as + (mach p B as - phase as i))
    ((2 * bin i + 1) * mach p B as + (mach p B as - phase as (i + 1)))

/-- The two holes of zone `k`. -/
private def holes (k : ℕ) : Finset ℕ :=
  Ico ((2 * k + 1) * mach p B as + 1) ((2 * k + 1) * mach p B as + 1 + hole p B as 1) ∪
    Ico ((2 * k + 2) * mach p B as + 1) ((2 * k + 2) * mach p B as + 1 + hole p B as 0)

/-- The slots of a job on time. -/
private def slots : Tag → Finset ℕ
  | .meter k => holes p B as k ∪ ({i ∈ range as.length | bin i = k}).biUnion (gap p B as bin)
  | g => Ico (window p B as g).1 (window p B as g).2

variable (hbin : ∀ i < as.length, bin i < p)

/-- The versions of an item on time cover each slot at most once, and never its gap. -/
private theorem item_le (i z : ℕ) :
    (List.range (2 * p)).countP (fun t => onTime bin (.u i t) &&
        decide (z ∈ slots p B as bin (.u i t))) +
      (List.range (2 * p)).countP (fun t => onTime bin (.s i t) &&
        decide (z ∈ slots p B as bin (.s i t))) +
      (if z ∈ gap p B as bin i then 1 else 0) ≤ 1 := by
  obtain ⟨hm, -⟩ := mach_facts p B as
  have h0 := phase_anti as (Nat.zero_le i)
  have h1 := phase_anti as (Nat.le_add_right i 1)
  have hz : z / mach p B as * mach p B as + z % mach p B as = z := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hδ : z % mach p B as < mach p B as := Nat.mod_lt _ (by omega)
  generalize z / mach p B as = n at hz
  generalize z % mach p B as = δ at hz hδ
  subst hz
  have hu := fun t => mem_window p B as (g := .u i t) (by simp [Tag.sort])
    (by simp only [start]; omega) (by simp only [start]; omega) n hδ
  have hs := fun t => mem_window p B as (g := .s i t) (by simp [Tag.sort])
    (by simp only [start]; omega) (by simp only [start]; omega) n hδ
  have cu := countP_le_ite (Q := 2 * p) (P := fun t => onTime bin (.u i t) &&
      decide (n * mach p B as + δ ∈ slots p B as bin (.u i t)))
    (if mach p B as - phase as i ≤ δ then n else n - 1)
    (c := n ≤ 2 * bin i + if mach p B as - phase as i ≤ δ then 0 else 1) fun t ht => by
      simp only [onTime, slots, Bool.and_eq_true, decide_eq_true_eq, hu, day_u] at ht
      obtain ⟨h2, h3⟩ := ht
      split_ifs at h3 <;> split_ifs <;> omega
  have cs := countP_le_ite (Q := 2 * p) (P := fun t => onTime bin (.s i t) &&
      decide (n * mach p B as + δ ∈ slots p B as bin (.s i t)))
    (if mach p B as - phase as (i + 1) ≤ δ then n - 1 else n - 2)
    (c := 2 * bin i + 1 + (if mach p B as - phase as (i + 1) ≤ δ then 0 else 1) ≤ n) fun t ht => by
      simp only [onTime, slots, Bool.and_eq_true, decide_eq_true_eq, hs, day_s] at ht
      obtain ⟨h2, h3⟩ := ht
      split_ifs at h3 <;> split_ifs <;> omega
  have hg : n * mach p B as + δ ∈ gap p B as bin i ↔ n = 2 * bin i + 1 ∧
      mach p B as - phase as i ≤ δ ∧ δ < mach p B as - phase as (i + 1) := by
    simp only [gap, mem_Ico]
    generalize 2 * bin i + 1 = a
    constructor
    · intro h
      rcases Nat.lt_trichotomy n a with h' | rfl | h'
      · have := Nat.mul_le_mul_right (mach p B as) (Nat.succ_le_of_lt h')
        rw [Nat.succ_mul] at this
        omega
      · omega
      · have := Nat.mul_le_mul_right (mach p B as) (Nat.succ_le_of_lt h')
        rw [Nat.succ_mul] at this
        omega
    · rintro ⟨rfl, h⟩; omega
  simp only [hg]
  split_ifs at * <;> omega

/-- A lane covers each slot at most once, and never its hole. -/
private theorem lane_le {K ℓ z : ℕ} (hℓ : ℓ ≤ hole p B as 1) :
    (lane p K ℓ).countP (fun g => onTime bin g && decide (z ∈ slots p B as bin g)) +
      (if z ∈ Ico (K * mach p B as + 1) (K * mach p B as + 1 + ℓ) then 1 else 0) ≤ 1 := by
  obtain ⟨hm, -⟩ := mach_facts p B as
  have hz : z / mach p B as * mach p B as + z % mach p B as = z := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hδ : z % mach p B as < mach p B as := Nat.mod_lt _ (by omega)
  generalize z / mach p B as = n at hz
  generalize z % mach p B as = δ at hz hδ
  subst hz
  have hb := fun t ρ (hρ : ρ ≤ ℓ) => mem_window p B as (g := .bg t ρ) (by simp [Tag.sort])
    (by simp only [start]; omega) (by simp only [start]; omega) n hδ
  have hh : n * mach p B as + δ ∈ Ico (K * mach p B as + 1) (K * mach p B as + 1 + ℓ) →
      n = K ∧ 1 ≤ δ ∧ δ ≤ ℓ := by
    rw [mem_Ico]
    intro h
    rcases Nat.lt_trichotomy n K with h' | rfl | h'
    · have := Nat.mul_le_mul_right (mach p B as) (Nat.succ_le_of_lt h')
      rw [Nat.succ_mul] at this
      omega
    · omega
    · have := Nat.mul_le_mul_right (mach p B as) (Nat.succ_le_of_lt h')
      rw [Nat.succ_mul] at this
      omega
  rw [lane, List.countP_map]
  have := countP_le_ite (Q := 2 * p + 2) (P := (fun g => onTime bin g &&
      decide (n * mach p B as + δ ∈ slots p B as bin g)) ∘
        fun n => .bg n (if n < K then 0 else ℓ))
    (if (if n < K then 0 else ℓ) + 1 ≤ δ then n else n - 1)
    (c := ¬(n = K ∧ 1 ≤ δ ∧ δ ≤ ℓ)) fun t ht => by
      rw [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq] at ht
      have h := (hb _ _ (by split_ifs <;> omega)).mp ht.2
      rw [day_bg] at h
      split_ifs at h <;> split_ifs <;> omega
  by_cases h : n * mach p B as + δ ∈ Ico (K * mach p B as + 1) (K * mach p B as + 1 + ℓ)
  · rw [ite_eq_right (not_not.mpr (hh h))] at this
    rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    exact this.trans (by split_ifs <;> omega)

private theorem ite_or_le (a b : Prop) [Decidable a] [Decidable b] :
    (if a ∨ b then 1 else 0) ≤ (if a then 1 else 0) + if b then 1 else 0 := by
  split_ifs <;> simp_all

include hbin

/-- At most `m` jobs on time share a slot. -/
private theorem load_le (z : ℕ) : (tags p B as).countP
    (fun g => onTime bin g && decide (z ∈ slots p B as bin g)) ≤ mach p B as := by
  classical
  obtain ⟨-, h01, -, hm⟩ := mach_facts p B as
  have hi := sum_le_sum fun i (_ : i ∈ range as.length) => item_le p B as bin i z
  have hl := sum_le_sum fun k (_ : k ∈ range p) => Nat.add_le_add
    (lane_le p B as bin (K := 2 * k + 1) (z := z) le_rfl)
    (lane_le p B as bin (K := 2 * k + 2) (z := z) h01)
  have h0 := Nat.mul_le_mul_left (mach p B as - as.length - 2 * p)
    ((Nat.le_add_right _ _).trans (lane_le p B as bin (K := 0) (ℓ := 0) (z := z) (Nat.zero_le _)))
  have hmet : (List.range p).countP (fun k => onTime bin (.meter k) &&
      decide (z ∈ slots p B as bin (.meter k))) ≤
      ∑ k ∈ range p, ((if z ∈ Ico ((2 * k + 1) * mach p B as + 1)
          ((2 * k + 1) * mach p B as + 1 + hole p B as 1) then 1 else 0) +
        if z ∈ Ico ((2 * k + 2) * mach p B as + 1)
          ((2 * k + 2) * mach p B as + 1 + hole p B as 0) then 1 else 0) +
      ∑ i ∈ range as.length, if z ∈ gap p B as bin i then 1 else 0 := by
    rw [countP_eq_sum, sum_map_range, ← sum_fiberwise_of_maps_to (t := range p) (g := bin)
      fun i hi => mem_range.mpr (hbin i (mem_range.mp hi)), ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    simp only [onTime, slots, holes, Bool.true_and, decide_eq_true_eq, mem_union]
    refine (ite_or_le _ _).trans (Nat.add_le_add (ite_or_le _ _) ?_)
    split_ifs with h
    · obtain ⟨i, hi, hz⟩ := mem_biUnion.mp h
      exact (by rw [ite_eq_left hz] : 1 = if z ∈ gap p B as bin i then 1 else 0).le.trans
        (single_le_sum (f := fun i => if z ∈ gap p B as bin i then 1 else 0)
          (fun _ _ => Nat.zero_le _) hi)
    · exact Nat.zero_le _
  simp only [sum_add_distrib, sum_const, card_range, smul_eq_mul] at hi hl hmet
  rw [countP_tags, sum_add_distrib, sum_add_distrib]
  omega

/-- At most `N (2 p - 1)` jobs are late. -/
private theorem late_le :
    (tags p B as).countP (fun g => !onTime bin g) ≤ as.length * (2 * p - 1) := by
  have hl : ∀ K ℓ, (lane p K ℓ).countP (fun g => !onTime bin g) = 0 := fun K ℓ => by
    simp [lane, onTime]
  have hi : ∀ σ Q, (List.range Q).countP (fun t => !decide (t ≤ σ)) +
      (List.range Q).countP (fun t => !decide (σ ≤ t)) = Q - if σ < Q then 1 else 0 := by
    intro σ Q
    induction Q with
    | zero => simp
    | succ Q ih =>
      simp only [List.range_succ, List.countP_append, List.countP_singleton]
      split_ifs at * <;> simp_all <;> omega
  have hm : (List.range p).countP (fun k => !onTime bin (.meter k)) = 0 := by simp [onTime]
  rw [countP_tags]
  simp only [hl, hm, Nat.mul_zero, Nat.add_zero, sum_const_zero]
  refine (sum_le_card_nsmul _ _ (2 * p - 1) fun i hi' => ?_).trans (by simp)
  have := hbin i (mem_range.mp hi')
  exact (hi (2 * bin i) (2 * p)).trans_le (by rw [ite_eq_left (by omega)])

omit hbin in
/-- The slots of a meter lie in its window. -/
private theorem slots_window (k : ℕ) {z : ℕ} (hz : z ∈ slots p B as bin (.meter k)) :
    (window p B as (.meter k)).1 ≤ z ∧ z < (window p B as (.meter k)).2 := by
  obtain ⟨hm, h01, -⟩ := mach_facts p B as
  have e2 : (2 * k + 2) * mach p B as = (2 * k + 1) * mach p B as + mach p B as := by ring
  have e3 : (2 * k + 3) * mach p B as = (2 * k + 1) * mach p B as + 2 * mach p B as := by ring
  simp only [slots, holes, mem_union, mem_biUnion, mem_filter, mem_Ico] at hz
  simp only [window]
  rw [e2] at hz
  rw [e3]
  rcases hz with (hz | hz) | ⟨i, ⟨-, rfl⟩, hz⟩
  · omega
  · omega
  · simp only [gap, mem_Ico] at hz
    have := phase_anti as (Nat.zero_le i)
    omega

omit hbin in
/-- The number of slots of a meter: its holes, and the gaps of the items of its bin. -/
private theorem card_slots (k : ℕ) :
    #(slots p B as bin (.meter k)) = hole p B as 1 + hole p B as 0 +
      ∑ i ∈ range as.length with bin i = k, (as.getD i 0 + lift as) := by
  obtain ⟨hm, h01, -⟩ := mach_facts p B as
  have e2 : (2 * k + 2) * mach p B as = (2 * k + 1) * mach p B as + mach p B as := by ring
  have hg : ∀ i ∈ {i ∈ range as.length | bin i = k}, gap p B as bin i =
      Ico ((2 * k + 1) * mach p B as + (mach p B as - phase as i))
        ((2 * k + 1) * mach p B as + (mach p B as - phase as (i + 1))) := fun i hi => by
    rw [gap, (mem_filter.mp hi).2]
  rw [slots, holes, card_union_of_disjoint, card_union_of_disjoint, card_biUnion,
    Nat.card_Ico, Nat.card_Ico, sum_congr rfl fun i hi => by rw [hg i hi, Nat.card_Ico],
    sum_congr rfl fun i hi => (?_ : _ = as.getD i 0 + lift as)]
  · omega
  · have h1 := phase_succ as (mem_range.mp (mem_filter.mp hi).1)
    have h2 := phase_anti as (Nat.zero_le i)
    omega
  · intro i hi j hj hij
    rw [Function.onFun, hg i hi, hg j hj]
    refine disjoint_left.mpr fun x hx hx' => ?_
    rw [mem_Ico] at hx hx'
    have h1 := phase_anti as (Nat.zero_le i)
    have h2 := phase_anti as (Nat.zero_le j)
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := phase_anti as (show i + 1 ≤ j from h); omega
    · have := phase_anti as (show j + 1 ≤ i from h); omega
  · refine disjoint_left.mpr fun x hx hx' => ?_
    rw [mem_Ico] at hx hx'
    omega
  · refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨i, hi, hx'⟩ := mem_biUnion.mp hx'
    rw [hg i hi, mem_Ico] at hx'
    rw [mem_union, mem_Ico, mem_Ico] at hx
    have := phase_anti as (Nat.zero_le i)
    omega

end Forward

/-! ### A packing from a schedule -/

section Converse

variable {p B : ℕ} {as : List ℕ} {S : Fin (sched p B as).2.1.length → Finset ℕ}

variable (S) in
/-- The job has a slot at or after its due date. -/
private abbrev Late (j : Fin (sched p B as).2.1.length) : Prop :=
  ∃ z ∈ S j, (window p B as (tagAt p B as j)).2 < z + 1

variable (p B as S) in
/-- The slots of a schedule with the allowed number of late jobs. -/
private structure Plan : Prop where
  card : ∀ j, #(S j) = mach p B as
  load : ∀ z, #{j | z ∈ S j} ≤ mach p B as
  release : ∀ j, ∀ z ∈ S j, (window p B as (tagAt p B as j)).1 ≤ z
  late : #{j | Late S j} ≤ as.length * (2 * p - 1)

/-- A job on time without slack uses every slot of its window. -/
private theorem Plan.mem (h : Plan p B as S) {j : Fin (sched p B as).2.1.length} {n δ : ℕ}
    (hj : ¬Late S j) (hs : (tagAt p B as j).sort < 2) (hδ : δ < mach p B as)
    (hd : day p B as δ (tagAt p B as j) = n) : n * mach p B as + δ ∈ S j := by
  obtain ⟨h1, h2, -⟩ := start_of_mem p B as (tagAt_mem p B as j) hs
  have hw : (window p B as (tagAt p B as j)).2 =
      (window p B as (tagAt p B as j)).1 + mach p B as := by
    cases hg : tagAt p B as j <;> first | rfl | simp [hg, Tag.sort] at hs
  have hS : S j = Ico (window p B as (tagAt p B as j)).1 (window p B as (tagAt p B as j)).2 := by
    refine eq_of_subset_of_card_le (fun z hz => mem_Ico.mpr ⟨h.release j z hz, ?_⟩) ?_
    · exact not_le.mp fun hc => hj ⟨z, hz, Nat.lt_succ_of_le hc⟩
    · rw [h.card, Nat.card_Ico, hw]; omega
  rw [hS]
  exact (mem_window p B as hs h1 h2 n hδ).mpr hd

private theorem countP_track (f : Tag → Bool) : (tags p B as).countP (fun g => g.sort == 0 && f g) =
    ∑ i ∈ range as.length, ((List.range (2 * p)).countP (fun t => f (.u i t)) +
      (List.range (2 * p)).countP fun t => f (.s i t)) := by
  have hl : ∀ K ℓ, (lane p K ℓ).countP (fun g => g.sort == 0 && f g) = 0 := fun K ℓ =>
    List.countP_eq_zero.mpr fun g hg => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp hg
      simp [Tag.sort]
  have hm : (List.range p).countP (fun k => (Tag.meter k).sort == 0 && f (.meter k)) = 0 := by
    simp [Tag.sort]
  rw [countP_tags]
  simp only [hl, hm, Nat.mul_zero, Nat.add_zero, sum_const_zero]
  rfl

/-- Track jobs are not in the free slots of their starting day. -/
private theorem day_track {g : Tag} (hg : g ∈ tags p B as) (hs : g.sort = 0) {δ : ℕ}
    (hδ : δ + phase as 0 < mach p B as) : day p B as δ g = (start p B as g).1 + 1 := by
  have := (start_of_mem p B as hg (by omega)).2.2.2 hs
  rw [day, ite_eq_right (by omega)]

/-- Seen from slot `0`, each item has at least two versions on each of the days `2, …, 2 p`, and
at least one on the days `1` and `2 p + 1`. -/
private theorem track_ge {n : ℕ} (hp : 1 ≤ p) (h1 : 1 ≤ n) (h2 : n ≤ 2 * p + 1) :
    as.length * (if 2 ≤ n ∧ n ≤ 2 * p then 2 else 1) ≤
      (tags p B as).countP fun g => g.sort == 0 && day p B as 0 g == n := by
  obtain ⟨hm, -⟩ := mach_facts p B as
  rw [countP_track]
  refine le_of_eq_of_le (by simp) (sum_le_sum (f := fun _ => if 2 ≤ n ∧ n ≤ 2 * p then 2 else 1)
    fun i _ => ?_)
  have hu : n ≤ 2 * p → 1 ≤ (List.range (2 * p)).countP fun t => day p B as 0 (.u i t) == n :=
    fun h => one_le_countP (n - 1) (by omega) (by
      have := phase_anti as (Nat.zero_le i)
      rw [day_u, ite_eq_right (by omega), beq_iff_eq]; omega)
  have hs : 2 ≤ n → 1 ≤ (List.range (2 * p)).countP fun t => day p B as 0 (.s i t) == n :=
    fun h => one_le_countP (n - 2) (by omega) (by
      have := phase_anti as (Nat.zero_le (i + 1))
      rw [day_s, ite_eq_right (by omega), beq_iff_eq]; omega)
  split_ifs with h
  · exact Nat.add_le_add (hu h.2) (hs h.1)
  · rcases Nat.lt_or_ge (2 * p) n with h' | h'
    · exact (hs (by omega)).trans (Nat.le_add_left _ _)
    · exact (hu h').trans (Nat.le_add_right _ _)

/-- The slot `δ` of a day is one of the two that no lane leaves free: seen from there, `N` late
jobs belong to each of the days `2, …, 2 p`, and there are no other late jobs. -/
private theorem Plan.late_days (h : Plan p B as S) {δ : ℕ} (hδ : δ = 0 ∨ δ = hole p B as 1 + 1) :
    (∀ j, Late S j → 2 ≤ day p B as δ (tagAt p B as j) ∧ day p B as δ (tagAt p B as j) ≤ 2 * p) ∧
      ∀ n, 2 ≤ n → n ≤ 2 * p → #{j | Late S j ∧ day p B as δ (tagAt p B as j) = n} =
        as.length := by
  obtain ⟨hm, h01, -, hN⟩ := mach_facts p B as
  have hge : ∀ n ∈ Icc 2 (2 * p), as.length ≤
      #{j ∈ ({j | Late S j} : Finset _) | day p B as δ (tagAt p B as j) = n} := by
    intro n hn
    rw [mem_Icc] at hn
    have hb := bg_ge p B as (n := n) (δ := δ) (by omega) (by omega)
      (by rintro ⟨k, -, h | h⟩ <;> omega)
    have ht := track_ge (p := p) (B := B) (as := as) (n := n) (by omega) (by omega)
      (by omega)
    rw [ite_eq_left hn] at ht
    rw [← card_tagAt] at hb ht
    have hl := h.load (n * mach p B as + δ)
    have : #{j | ((tagAt p B as j).sort == 1 && day p B as δ (tagAt p B as j) == n) = true} +
        #{j | ((tagAt p B as j).sort == 0 && day p B as 0 (tagAt p B as j) == n) = true} ≤
        #{j | n * mach p B as + δ ∈ S j} +
          #{j ∈ ({j | Late S j} : Finset _) | day p B as δ (tagAt p B as j) = n} := by
      rw [filter_filter]
      simp only [card_filter, ← sum_add_distrib, Bool.and_eq_true, beq_iff_eq]
      refine sum_le_sum fun j _ => ?_
      have hd : (tagAt p B as j).sort = 0 → day p B as 0 (tagAt p B as j) =
          day p B as δ (tagAt p B as j) := fun hs => by
        rw [day_track (tagAt_mem p B as j) hs (by omega),
          day_track (tagAt_mem p B as j) hs (by omega)]
      by_cases hj : Late S j
      · split_ifs <;> simp_all
      · have := h.mem (n := n) (δ := δ) (j := j) hj
        split_ifs <;> simp_all <;> omega
    omega
  have hsum := sum_le_sum hge
  rw [sum_card_fiberwise_eq_card_filter] at hsum
  have hcst : ∑ _n ∈ Icc 2 (2 * p), as.length = as.length * (2 * p - 1) := by
    simp [Nat.mul_comm]
  rw [hcst] at hsum
  have hle := card_filter_le ({j | Late S j} : Finset _)
    fun j => day p B as δ (tagAt p B as j) ∈ Icc 2 (2 * p)
  have heq := le_antisymm hle (h.late.trans hsum)
  refine ⟨fun j hj => mem_Icc.mp (card_filter_eq_iff.mp heq j (by simpa using hj)),
    fun n h1 h2 => ?_⟩
  have h3 := (sum_eq_sum_iff_of_le hge).mp (by
    rw [sum_card_fiberwise_eq_card_filter, hcst]
    exact le_antisymm hsum (heq.le.trans h.late)) n (mem_Icc.mpr ⟨h1, h2⟩)
  rw [filter_filter] at h3
  exact h3.symm

/-- Background jobs are on time. -/
private theorem Plan.bg_onTime (h : Plan p B as S) (j : Fin (sched p B as).2.1.length)
    (hs : (tagAt p B as j).sort = 1) : ¬Late S j := by
  obtain ⟨hm, -⟩ := mach_facts p B as
  obtain ⟨-, c0⟩ := h.late_days (Or.inl rfl)
  obtain ⟨a1, c1⟩ := h.late_days (Or.inr rfl)
  -- otherwise take a late one that starts first
  suffices H : ∀ d j, (start p B as (tagAt p B as j)).1 = d → (tagAt p B as j).sort = 1 →
      ¬Late S j from H _ j rfl hs
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j hd hs hj
    obtain ⟨h1, -, h3, -⟩ := start_of_mem p B as (tagAt_mem p B as j) (by omega)
    have e1 : day p B as (hole p B as 1 + 1) (tagAt p B as j) = d := by
      rw [day, ite_eq_left (h3 hs), hd]
    have hr := a1 j hj
    have hlt := card_lt_card (s := {j | Late S j ∧ day p B as 0 (tagAt p B as j) = d})
      (t := {j | Late S j ∧ day p B as (hole p B as 1 + 1) (tagAt p B as j) = d}) ⟨?_, ?_⟩
    · rw [c0 d (by omega) (by omega), c1 d (by omega) (by omega)] at hlt
      exact lt_irrefl _ hlt
    · intro j' hj'
      simp only [mem_filter, mem_univ, true_and] at hj' ⊢
      refine ⟨hj'.1, ?_⟩
      rcases hg : (tagAt p B as j').sort with _ | _ | _
      · rw [day_track (tagAt_mem p B as j') hg (by omega), ← hj'.2,
          day_track (tagAt_mem p B as j') hg (by omega)]
      · have h1' := (start_of_mem p B as (tagAt_mem p B as j') (by omega)).1
        have h2' := hj'.2
        rw [day, ite_eq_right (by omega)] at h2'
        exact absurd hj'.1 (ih _ (by omega) j' rfl hg)
      · have h2' := hj'.2
        cases hg' : tagAt p B as j' <;> rw [hg'] at hg h2' <;> simp [Tag.sort] at hg
        simp [day, start] at h2'
        omega
    · intro hsub
      have hj' := hsub (mem_filter.mpr ⟨mem_univ j, hj, e1⟩)
      have h2' := (mem_filter.mp hj').2.2
      rw [day, ite_eq_right (by omega)] at h2'
      omega

/-- At least `N` versions of the items are on time on each of the days `1, …, 2 p + 1`. -/
private theorem Plan.track_onTime (h : Plan p B as S) (hp : 1 ≤ p) {n : ℕ} (h1 : 1 ≤ n)
    (h2 : n ≤ 2 * p + 1) :
    as.length ≤ #{j | ¬Late S j ∧ (tagAt p B as j).sort = 0 ∧
      day p B as 0 (tagAt p B as j) = n} := by
  obtain ⟨a0, c0⟩ := h.late_days (Or.inl rfl)
  have ht := track_ge (B := B) (as := as) hp h1 h2
  rw [← card_tagAt] at ht
  have hs : #{j | ((tagAt p B as j).sort == 0 && day p B as 0 (tagAt p B as j) == n) = true} ≤
      #{j | ¬Late S j ∧ (tagAt p B as j).sort = 0 ∧ day p B as 0 (tagAt p B as j) = n} +
        #{j | Late S j ∧ day p B as 0 (tagAt p B as j) = n} := by
    simp only [card_filter, ← sum_add_distrib, Bool.and_eq_true, beq_iff_eq]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : Late S j <;> split_ifs <;> simp_all
  by_cases hn : 2 ≤ n ∧ n ≤ 2 * p
  · rw [c0 n hn.1 hn.2] at hs
    rw [ite_eq_left hn] at ht
    omega
  · have : #{j | Late S j ∧ day p B as 0 (tagAt p B as j) = n} = 0 :=
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j _ hj => hn (hj.2 ▸ a0 j hj.1))
    rw [ite_eq_right hn] at ht
    omega

/-- On the days `1, …, 2 p + 1`, at most `N` meters and versions on time run through a slot outside
the holes. -/
private theorem Plan.load_track (h : Plan p B as S) {n δ : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2 * p + 1)
    (hδ : δ < mach p B as) (hh : ¬InHole p B as n δ) :
    #{j | (tagAt p B as j).sort = 2 ∧ n * mach p B as + δ ∈ S j} +
      #{j | ¬Late S j ∧ (tagAt p B as j).sort = 0 ∧ day p B as δ (tagAt p B as j) = n} ≤
        as.length := by
  have hN := (mach_facts p B as).2.2.2
  have hb := bg_ge p B as h1 h2 hh
  rw [← card_tagAt] at hb
  have hl := h.load (n * mach p B as + δ)
  have : #{j | (tagAt p B as j).sort = 2 ∧ n * mach p B as + δ ∈ S j} +
      #{j | ¬Late S j ∧ (tagAt p B as j).sort = 0 ∧ day p B as δ (tagAt p B as j) = n} +
      #{j | ((tagAt p B as j).sort == 1 && day p B as δ (tagAt p B as j) == n) = true} ≤
      #{j | n * mach p B as + δ ∈ S j} := by
    simp only [card_filter, ← sum_add_distrib, Bool.and_eq_true, beq_iff_eq]
    refine sum_le_sum fun j _ => ?_
    have h3 := h.mem (n := n) (δ := δ) (j := j)
    have h4 := h.bg_onTime j
    split_ifs <;> simp_all
  omega

/-- In the free slots of the days `1, …, 2 p + 1`, a meter runs only in holes. -/
private theorem Plan.free (h : Plan p B as S) (hp : 1 ≤ p) {n δ : ℕ} (h1 : 1 ≤ n)
    (h2 : n ≤ 2 * p + 1) (hδ : δ + phase as 0 < mach p B as) {j : Fin (sched p B as).2.1.length}
    (hj : (tagAt p B as j).sort = 2) (hz : n * mach p B as + δ ∈ S j) : InHole p B as n δ := by
  by_contra hh
  have hl := h.load_track h1 h2 (by omega) hh
  have ht := h.track_onTime hp h1 h2
  have hpos : 0 < #{j | (tagAt p B as j).sort = 2 ∧ n * mach p B as + δ ∈ S j} :=
    card_pos.mpr ⟨j, by simpa using ⟨hj, hz⟩⟩
  have he : #{j | ¬Late S j ∧ (tagAt p B as j).sort = 0 ∧ day p B as 0 (tagAt p B as j) = n} =
      #{j | ¬Late S j ∧ (tagAt p B as j).sort = 0 ∧ day p B as δ (tagAt p B as j) = n} := by
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and, and_congr_right_iff]
    intro _ hs
    rw [day_track (tagAt_mem p B as j) hs (by omega),
      day_track (tagAt_mem p B as j) hs hδ]
  omega

variable (S) in
/-- The number of versions of day `n` on time that start no later than the block of item `i`. -/
private def passed (i n : ℕ) : ℕ := #{j | ¬Late S j ∧ (tagAt p B as j).sort = 0 ∧
  day p B as 0 (tagAt p B as j) = n ∧ (start p B as (tagAt p B as j)).2 ≤ mach p B as - phase as i}

/-- On the days `1, …, 2 p`, the meters that run in a slot of the block of item `i` number at
most the drop of `passed` to the next day. -/
private theorem Plan.block (h : Plan p B as S) (hp : 1 ≤ p) {i n δ : ℕ} (h1 : 1 ≤ n)
    (h2 : n ≤ 2 * p) (h3 : mach p B as - phase as i ≤ δ)
    (h4 : δ < mach p B as - phase as (i + 1)) :
    #{j | (tagAt p B as j).sort = 2 ∧ n * mach p B as + δ ∈ S j} + passed S i (n + 1) ≤
      passed S i n := by
  obtain ⟨hm, h01, -⟩ := mach_facts p B as
  have hi := phase_anti as (Nat.zero_le i)
  have hl := h.load_track h1 (by omega) (δ := δ) (by omega)
    (by rintro ⟨k, -, h | h⟩ <;> omega)
  have ht := h.track_onTime hp h1 (by omega)
  have : #{j | ¬Late S j ∧ (tagAt p B as j).sort = 0 ∧ day p B as 0 (tagAt p B as j) = n} +
      passed S i (n + 1) ≤
      #{j | ¬Late S j ∧ (tagAt p B as j).sort = 0 ∧ day p B as δ (tagAt p B as j) = n} +
        passed S i n := by
    simp only [passed, card_filter, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases hs : (tagAt p B as j).sort = 0
    · have he : (start p B as (tagAt p B as j)).2 ≤ δ ↔
          (start p B as (tagAt p B as j)).2 ≤ mach p B as - phase as i := by
        refine ⟨fun hc => ?_, fun hc => hc.trans h3⟩
        have key : ∀ i', mach p B as - phase as i' ≤ δ →
            mach p B as - phase as i' ≤ mach p B as - phase as i := fun i' hi' => by
          rcases Nat.lt_or_ge i i' with h' | h'
          · have := phase_anti as (show i + 1 ≤ i' from h'); omega
          · have := phase_anti as h'; omega
        cases hg : tagAt p B as j <;> rw [hg] at hc hs <;>
          first | exact key _ hc | simp [Tag.sort] at hs
      rw [day_track (tagAt_mem p B as j) hs (by omega), day]
      simp only [← he]
      split_ifs <;> simp_all
    · simp [hs]
  omega

/-- `passed` is at most `i + 1` on day `1`. -/
private theorem passed_first (i : ℕ) (hi : i < as.length) : passed S i 1 ≤ i + 1 := by
  obtain ⟨hm, -⟩ := mach_facts p B as
  have h1 : passed S i 1 ≤ (tags p B as).countP fun g => g.sort == 0 &&
      (day p B as 0 g == 1 && decide ((start p B as g).2 ≤ mach p B as - phase as i)) := by
    rw [← card_tagAt]
    exact card_le_card fun j hj => by simp_all
  rw [countP_track] at h1
  refine h1.trans
    ((sum_le_sum (g := fun i' => if i' < i + 1 then 1 else 0) fun i' _ => ?_).trans ?_)
  · have h2 := phase_anti as (Nat.zero_le i')
    have h3 := phase_anti as (Nat.zero_le (i' + 1))
    rw [show (List.range (2 * p)).countP (fun t => day p B as 0 (.s i' t) == 1 &&
        decide ((start p B as (.s i' t)).2 ≤ mach p B as - phase as i)) = 0 from
      List.countP_eq_zero.mpr fun t _ ht => by
        rw [day_s, ite_eq_right (by omega)] at ht
        simp at ht, Nat.add_zero]
    refine countP_le_ite 0 fun t ht => ?_
    rw [day_u, ite_eq_right (by omega)] at ht
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
    simp only [start] at ht
    refine ⟨by omega, ?_⟩
    by_contra hc
    have h4 := phase_anti as (show i + 1 ≤ i' by omega)
    have h5 := phase_succ as hi
    have h6 := phase_anti as (Nat.zero_le i)
    simp only [lift] at h5
    omega
  · rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_one]
    exact (card_le_card fun x hx => mem_range.mpr (mem_filter.mp hx).2).trans_eq (card_range _)

/-- `passed` is at least `i` on day `2 p + 1`. -/
private theorem Plan.passed_last (h : Plan p B as S) (hp : 1 ≤ p) (i : ℕ) (hi : i < as.length) :
    i ≤ passed S i (2 * p + 1) := by
  obtain ⟨hm, -⟩ := mach_facts p B as
  obtain ⟨a0, -⟩ := h.late_days (Or.inl rfl)
  have h1 : (tags p B as).countP (fun g => g.sort == 0 && (day p B as 0 g == 2 * p + 1 &&
      decide ((start p B as g).2 ≤ mach p B as - phase as i))) ≤ passed S i (2 * p + 1) := by
    rw [← card_tagAt]
    refine card_le_card fun j hj => ?_
    simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hj ⊢
    exact ⟨fun hl => by have := a0 j hl; omega, hj⟩
  rw [countP_track] at h1
  refine le_trans ?_ h1
  calc i = ∑ i' ∈ range i, 1 := by simp
    _ ≤ _ := (sum_le_sum fun i' hi' => ?_).trans
      (sum_le_sum_of_subset (range_subset_range.mpr hi.le))
  refine le_trans ?_ (Nat.le_add_left _ _)
  have h2 := phase_anti as (Nat.zero_le (i' + 1))
  have h3 := phase_anti as (show i' + 1 ≤ i from mem_range.mp hi')
  refine one_le_countP (2 * p - 1) (by omega) ?_
  rw [day_s, ite_eq_right (by omega)]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  simp only [start]
  omega

variable (p B as) in
/-- Every slot after the free ones lies in the block of an item. -/
private theorem exists_block {δ : ℕ} (h1 : mach p B as - phase as 0 ≤ δ) (h2 : δ < mach p B as) :
    ∃ i < as.length, mach p B as - phase as i ≤ δ ∧ δ < mach p B as - phase as (i + 1) := by
  classical
  have hex : ∃ i, δ < mach p B as - phase as i := ⟨as.length, by rw [phase_length]; omega⟩
  have h0 : Nat.find hex ≠ 0 := fun h => by
    have := Nat.find_spec hex
    rw [h] at this
    omega
  have hle : Nat.find hex ≤ as.length := Nat.find_min' hex (by rw [phase_length]; omega)
  refine ⟨Nat.find hex - 1, by omega, not_lt.mp (Nat.find_min hex (by omega)), ?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  exact Nat.find_spec hex

/-- A schedule puts each item in a bin, the zone in which it changes version if there is one, so
that every bin receives at least the lifted target. -/
private theorem Plan.exists_bins (h : Plan p B as S) (hp : 1 ≤ p) : ∃ z : ℕ → ℕ,
    (∀ i < as.length, z i < p) ∧ ∀ k < p,
      target B as ≤ ∑ i ∈ range as.length with z i = k, (as.getD i 0 + lift as) := by
  classical
  obtain ⟨hm, h01, hsum, -⟩ := mach_facts p B as
  have hanti : ∀ i < as.length, ∀ n, 1 ≤ n → n ≤ 2 * p → passed S i (n + 1) ≤ passed S i n := by
    intro i hi n h1 h2
    have h3 := phase_succ as hi
    have h4 := phase_anti as (Nat.zero_le i)
    simp only [lift] at h3
    exact (Nat.le_add_left _ _).trans (h.block hp h1 h2 le_rfl (by omega))
  have hmono : ∀ i < as.length, ∀ a b, 1 ≤ a → a ≤ b → b ≤ 2 * p + 1 →
      passed S i b ≤ passed S i a := by
    intro i hi a b h1 hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b hab ih => exact fun hb => (hanti i hi b (by omega) (by omega)).trans (ih (by omega))
  have huniq : ∀ i < as.length, ∀ a b, a < b → b < p →
      passed S i (2 * a + 2) < passed S i (2 * a + 1) →
        ¬passed S i (2 * b + 2) < passed S i (2 * b + 1) := by
    intro i hi a b hab hb h1 h2
    have h3 := hmono i hi 1 (2 * a + 1) le_rfl (by omega) (by omega)
    have h4 := hmono i hi (2 * a + 2) (2 * b + 1) (by omega) (by omega) (by omega)
    have h5 := hmono i hi (2 * b + 2) (2 * p + 1) (by omega) (by omega) le_rfl
    have h6 := passed_first (S := S) i hi
    have h7 := h.passed_last hp i hi
    omega
  let z : ℕ → ℕ := fun i =>
    if hz : ∃ k < p, passed S i (2 * k + 2) < passed S i (2 * k + 1) then hz.choose else 0
  have hz : ∀ i < as.length, ∀ k < p,
      passed S i (2 * k + 2) < passed S i (2 * k + 1) → z i = k := by
    intro i hi k hk hd
    have hex : ∃ k < p, passed S i (2 * k + 2) < passed S i (2 * k + 1) := ⟨k, hk, hd⟩
    obtain ⟨hs1, hs2⟩ := hex.choose_spec
    rw [show z i = hex.choose from dite_eq_left hex]
    rcases Nat.lt_trichotomy hex.choose k with h' | h' | h'
    · exact absurd hd (huniq i hi _ _ h' hk hs2)
    · exact h'
    · exact absurd hs2 (huniq i hi _ _ h' hs1 hd)
  refine ⟨z, fun i _ => ?_, fun k hk => ?_⟩
  · by_cases hex : ∃ k < p, passed S i (2 * k + 2) < passed S i (2 * k + 1)
    · rw [show z i = hex.choose from dite_eq_left hex]; exact hex.choose_spec.1
    · rw [show z i = 0 from dite_eq_right hex]; exact hp
  -- the slots of the meter of zone `k`
  obtain ⟨j, hj⟩ : ∃ j, tagAt p B as j = .meter k := by
    obtain ⟨n, hn⟩ := List.mem_iff_get.mp (show Tag.meter k ∈ tags p B as by
      simpa [tags, lane] using hk)
    exact ⟨n.cast (by simp [sched]), hn⟩
  have hsub : S j ⊆ slots p B as z (.meter k) := by
    intro x hx
    have h1 := h.release j x hx
    have h2 : x < (window p B as (tagAt p B as j)).2 := by
      by_contra hc
      have := ((h.late_days (Or.inl rfl)).1 j ⟨x, hx, by omega⟩).1
      rw [hj] at this
      simp [day, start] at this
    have hs : (tagAt p B as j).sort = 2 := by rw [hj]; rfl
    rw [hj] at h1 h2
    simp only [window] at h1 h2
    have hxδ : x / mach p B as * mach p B as + x % mach p B as = x := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hδ : x % mach p B as < mach p B as := Nat.mod_lt _ (by omega)
    generalize x / mach p B as = n at hxδ
    generalize x % mach p B as = δ at hxδ hδ
    subst hxδ
    have e2 : (2 * k + 2) * mach p B as = (2 * k + 1) * mach p B as + mach p B as := by ring
    have e3 : (2 * k + 3) * mach p B as = (2 * k + 1) * mach p B as + 2 * mach p B as := by ring
    have hn1 : 2 * k + 1 ≤ n := by
      by_contra hc
      have := Nat.mul_le_mul_right (mach p B as) (show n + 1 ≤ 2 * k + 1 by omega)
      rw [Nat.succ_mul] at this
      omega
    have hn2 : n ≤ 2 * k + 2 := by
      by_contra hc
      have := Nat.mul_le_mul_right (mach p B as) (show 2 * k + 3 ≤ n by omega)
      omega
    simp only [slots, holes, mem_union, mem_Ico, mem_biUnion, mem_filter, mem_range]
    by_cases hf : δ + phase as 0 < mach p B as
    · left
      obtain ⟨k', -, ⟨rfl, h3⟩ | ⟨rfl, h3⟩⟩ := h.free hp (by omega) (by omega) hf hs hx
      · obtain rfl : k' = k := by omega
        left; omega
      · obtain rfl : k' = k := by omega
        right; omega
    · right
      obtain rfl : n = 2 * k + 1 := by
        by_contra hc
        obtain rfl : n = 2 * k + 2 := by omega
        omega
      obtain ⟨i, hi, h3, h4⟩ := exists_block p B as (δ := δ) (by omega) hδ
      have hb : _ + passed S i (2 * k + 2) ≤ _ :=
        h.block hp (n := 2 * k + 1) (by omega) (by omega) h3 h4
      have hpos : 0 < #{j | (tagAt p B as j).sort = 2 ∧
          (2 * k + 1) * mach p B as + δ ∈ S j} := card_pos.mpr ⟨j, by simpa using ⟨hs, hx⟩⟩
      have hzi := hz i hi k hk (by omega)
      exact ⟨i, ⟨hi, hzi⟩, by rw [gap, hzi, mem_Ico]; omega⟩
  have hc := card_le_card hsub
  rw [h.card, card_slots] at hc
  omega

end Converse

section Packing

variable {p B : ℕ} {as : List ℕ}

/-- Bins that each add up to the lifted target give a schedule. -/
private theorem feasible_of_bins (z : ℕ → ℕ) (hz : ∀ i < as.length, z i < p)
    (hk : ∀ k < p, ∑ i ∈ range as.length with z i = k, (as.getD i 0 + lift as) = target B as) :
    UnitOpenShopReleaseLateJobsFeasible (sched p B as) := by
  refine feasible_of_onTime _ {j | onTime z (tagAt p B as j) = true}
    (fun j => slots p B as z (tagAt p B as j)) (fun j _ => ?_) (fun t => ?_)
    (fun j _ t ht => ?_) ?_
  · change _ = mach p B as
    have hmem := tagAt_mem p B as j
    cases hg : tagAt p B as j with
    | meter k =>
      have hkp : k < p := by simpa [hg, tags, lane] using hmem
      have := (mach_facts p B as).2.2.1
      rw [card_slots, hk k hkp, this]
    | _ => simp [slots, window]
  · rw [filter_filter]
    refine le_of_eq_of_le (congrArg card (filter_congr fun j _ => ?_))
      ((card_tagAt p B as fun g => onTime z g && decide (t ∈ slots p B as z g)).trans_le
        (load_le p B as z hz t))
    rw [Bool.and_eq_true, decide_eq_true_eq]
  · rw [(dates p B as j).1, (dates p B as j).2]
    cases hg : tagAt p B as j <;> rw [hg] at ht <;>
      first | exact slots_window p B as z _ ht | exact mem_Ico.mp ht
  · refine le_of_eq_of_le (congrArg card ?_)
      ((card_tagAt p B as fun g => !onTime z g).trans_le (late_le p B as z hz))
    ext j
    simp

/-- The lifted items of a bin add up to its items and one shift for each of them. -/
private theorem sum_bin (z : ℕ → ℕ) (bin : Fin as.length → Fin p)
    (h : ∀ i : Fin as.length, z i = bin i) (q : Fin p) :
    ∑ i ∈ range as.length with z i = q, (as.getD i 0 + lift as) =
      ∑ i with bin i = q, as.get i + #{i | bin i = q} * lift as := by
  rw [sum_filter, sum_range, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [h, List.getD_eq_getElem _ _ i.2]
  simp only [Fin.val_inj, List.get_eq_getElem]

private theorem sum_get : ∑ i, as.get i = as.sum := by simp

/-- For `p ≥ 1` and `4 p` items with sum `p B`, the instance is feasible exactly when the items
split into `p` bins of four items with sum `B`. -/
private theorem feasible_iff_exactFourBin (hp : 1 ≤ p) (hlen : as.length = 4 * p)
    (hsum : as.sum = p * B) :
    UnitOpenShopReleaseLateJobsFeasible (sched p B as) ↔ ExactFourBin p B as := by
  classical
  constructor
  · intro h
    obtain ⟨S, hS1, hS2, hS3, hS4⟩ := (feasible_iff_slots _).mp h
    simp only [(dates p B as _).1, (dates p B as _).2] at hS3 hS4
    obtain ⟨z, hz, hk⟩ := Plan.exists_bins (S := S) ⟨hS1, hS2, hS3, hS4⟩ hp
    -- every bin collects exactly the lifted target
    have htot : ∑ k ∈ range p, ∑ i ∈ range as.length with z i = k, (as.getD i 0 + lift as) =
        p * target B as := by
      rw [sum_fiberwise_of_maps_to fun i hi => mem_range.mpr (hz i (mem_range.mp hi)),
        sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range, target, hlen]
      have : ∑ i : Fin as.length, as.getD i 0 = as.sum := by
        rw [← sum_get]
        exact sum_congr rfl fun i _ => List.getD_eq_getElem _ _ i.2
      rw [← hlen, this, hsum, hlen]
      ring
    have heq := (sum_eq_sum_iff_of_le fun k hk' => hk k (mem_range.mp hk')).mp
      (by rw [htot]; simp)
    obtain ⟨bin, hbin⟩ : ∃ bin : Fin as.length → Fin p, ∀ i : Fin as.length, z i = bin i :=
      ⟨fun i => ⟨z i, hz i i.2⟩, fun _ => rfl⟩
    refine ⟨bin, forall_and.mp fun q => ?_⟩
    have h1 := heq q (mem_range.mpr q.2)
    rw [sum_bin z bin hbin q, target] at h1
    -- the items and `B` are below the shift, so the shift counts the items
    have h2 : ∑ i with bin i = q, as.get i < lift as :=
      Nat.lt_succ_of_le ((sum_le_sum_of_subset (filter_subset _ _)).trans_eq sum_get)
    have h3 : B < lift as :=
      Nat.lt_succ_of_le (by rw [hsum]; exact Nat.le_mul_of_pos_left B hp)
    generalize ∑ i with bin i = q, as.get i = s at *
    generalize #{i | bin i = q} = c at *
    have h4 := congrArg (· / lift as) h1
    have h5 := congrArg (· % lift as) h1
    simp only [Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h2), Nat.div_eq_of_lt h2,
      Nat.div_eq_of_lt h3, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt h3] at h4 h5
    omega
  · rintro ⟨bin, h1, h2⟩
    have hz : ∀ i : Fin as.length, (if h : (i : ℕ) < as.length then (bin ⟨i, h⟩ : ℕ) else 0) =
        bin i := fun i => dite_eq_left i.2
    refine feasible_of_bins (fun i => if h : i < as.length then bin ⟨i, h⟩ else 0)
      (fun i hi => (hz ⟨i, hi⟩).trans_lt (bin _).2) fun k hk => ?_
    exact (sum_bin _ bin hz ⟨k, hk⟩).trans (by rw [h1, h2, target])

end Packing

/-! ### The triples of `colorTriples` -/

section Triples

private theorem sum_map_flatMap_range {α : Type*} (h : α → ℕ) (g : ℕ → List α) (n : ℕ) :
    (((List.range n).flatMap g).map h).sum = ∑ i ∈ range n, ((g i).map h).sum := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]; rfl

/-- A sum over an initial segment, in blocks of length `b`. -/
private theorem sum_range_blocks (F : ℕ → ℕ) (a b : ℕ) :
    ∑ i ∈ range (a * b), F i = ∑ j ∈ range a, ∑ k ∈ range b, F (j * b + k) := by
  simp only [sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

/-- The numbers `3 (e n + v) + c` run once through the segment below `3 n m`. -/
private theorem sum_grid (F : ℕ → ℕ) (n m : ℕ) :
    (∑ v ∈ range n, ∑ e ∈ range m, F (3 * (e * n + v) + 0)) +
      (∑ v ∈ range n, ∑ e ∈ range m, F (3 * (e * n + v) + 1)) +
      (∑ v ∈ range n, ∑ e ∈ range m, F (3 * (e * n + v) + 2)) =
      ∑ i ∈ range (3 * n * m), F i := by
  have hc : ∀ c, ∑ v ∈ range n, ∑ e ∈ range m, F (3 * (e * n + v) + c) =
      ∑ e ∈ range m, ∑ v ∈ range n, F (3 * (e * n + v) + c) := fun c => sum_comm
  rw [show 3 * n * m = m * n * 3 by ring, sum_range_blocks, sum_range_blocks _ m n, hc, hc, hc]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun e _ => sum_congr rfl fun v _ => ?_
  simp only [sum_range_succ, range_zero, sum_empty, Nat.zero_add]
  rw [Nat.mul_comm (e * n + v) 3]

/-- A cyclic shift does not change a sum. -/
private theorem sum_rotate (G : ℕ → ℕ) (m : ℕ) :
    ∑ e ∈ range m, G ((e + 1) % m) = ∑ e ∈ range m, G e := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ, Nat.mod_self, sum_range_succ' G]
    congr 1
    refine sum_congr rfl fun e he => ?_
    rw [Nat.mod_eq_of_lt (by have := mem_range.mp he; omega)]

/-- Splitting off the two ends of an edge; the other vertices are numbered by `dummyRank`. -/
private theorem sum_ends {n u w : ℕ} (hu : u < n) (hw : w < n) (huw : u ≠ w) (a b : ℕ) (H : ℕ → ℕ) :
    ∑ v ∈ range n, (if v = u then a else if v = w then b else H (dummyRank u w v)) =
      a + b + ∑ d ∈ range (n - 2), H d := by
  have hwm : w ∈ (range n).erase u := mem_erase.mpr ⟨huw.symm, mem_range.mpr hw⟩
  rw [← add_sum_erase _ _ (mem_range.mpr hu), ← add_sum_erase _ _ hwm]
  have e : ∑ v ∈ ((range n).erase u).erase w,
      (if v = u then a else if v = w then b else H (dummyRank u w v)) =
      ∑ d ∈ range (n - 2), H d := by
    have hinj : Set.InjOn (dummyRank u w) (((range n).erase u).erase w : Finset ℕ) := by
      intro x hx y hy hxy
      simp only [coe_erase, coe_range, Set.mem_sdiff, Set.mem_Iio, Set.mem_singleton_iff] at hx hy
      simp only [dummyRank] at hxy
      split_ifs at hxy <;> omega
    have himg : (((range n).erase u).erase w).image (dummyRank u w) = range (n - 2) := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
        simp only [mem_erase, mem_range] at hv
        simp only [dummyRank, mem_range]
        split_ifs <;> omega
      · rw [card_image_of_injOn hinj, card_erase_of_mem hwm,
          card_erase_of_mem (mem_range.mpr hu), card_range, card_range]
        omega
    rw [← himg, sum_image hinj]
    refine sum_congr rfl fun v hv => ?_
    simp only [mem_erase] at hv
    rw [ite_eq_right hv.2.1, ite_eq_right hv.1]
  rw [e, ite_eq_left rfl, ite_eq_right huw.symm, ite_eq_left rfl]
  omega

/-- The summation over the last block of coordinates. -/
private theorem sum_blocks_tail (F : ℕ → ℕ) (n m : ℕ) :
    ∑ j ∈ range (m * (n + 1)), F (3 * n * m + j) =
      ∑ e ∈ range m, ∑ r ∈ range (n + 1), F (3 * n * m + e * (n + 1) + r) := by
  rw [sum_range_blocks (fun j => F (3 * n * m + j))]
  simp only [Nat.add_assoc]

/-- The coordinates of a block: `0, 1, 2` and the dummies. -/
private theorem sum_block_split (F : ℕ → ℕ) {n : ℕ} (hn : 3 ≤ n) :
    ∑ r ∈ range (n + 1), F r = F 0 + F 1 + F 2 + ∑ d ∈ range (n - 2), F (3 + d) := by
  rw [show n + 1 = 3 + (n - 2) by omega, sum_range_add]
  simp [sum_range_succ]

variable {n : ℕ} {es : List (ℕ × ℕ)}

/-- Summing over the first coordinates of the triples. -/
private theorem sum_fst (hn : 3 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (F : ℕ → ℕ) :
    ((colorTriples n es).map fun t => F t.1).sum =
      2 * ∑ i ∈ range (3 * n * es.length), F i +
        3 * ∑ j ∈ range (es.length * (n + 1)), F (3 * n * es.length + j) := by
  have hport : ∀ c, ((portTriples n es c).map fun t => F t.1).sum =
      ∑ e ∈ range es.length, (F (3 * n * es.length + e * (n + 1)) +
        F (3 * n * es.length + e * (n + 1) + 1) +
        ∑ d ∈ range (n - 2), F (3 * n * es.length + e * (n + 1) + 3 + d)) := by
    intro c
    simp only [portTriples, sum_map_flatMap_range, List.map_map, sum_map_range,
      Function.comp_def]
    rw [sum_comm]
    refine sum_congr rfl fun e he => ?_
    have hm : es.getD e (0, 0) ∈ es := by
      rw [List.getD_eq_getElem _ _ (mem_range.mp he)]; exact List.getElem_mem _
    obtain ⟨h1, h2, h3⟩ := hes _ hm
    rw [← sum_ends h1 h2 h3 _ _ fun d => F (3 * n * es.length + e * (n + 1) + 3 + d)]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> rfl
  simp only [colorTriples, List.map_append, List.sum_append, hport, freeTriples, passTriples,
    absorbTriples, sum_map_flatMap_range, List.map_map, sum_map_range, Function.comp_def]
  have hg := sum_grid F n es.length
  rw [sum_blocks_tail]
  have hb : ∀ e, ∑ r ∈ range (n + 1), F (3 * n * es.length + e * (n + 1) + r) =
      F (3 * n * es.length + e * (n + 1) + 2) + (F (3 * n * es.length + e * (n + 1)) +
        F (3 * n * es.length + e * (n + 1) + 1) +
        ∑ d ∈ range (n - 2), F (3 * n * es.length + e * (n + 1) + 3 + d)) := by
    intro e
    rw [sum_block_split (fun r => F (3 * n * es.length + e * (n + 1) + r)) hn]
    simp only [Nat.add_zero, ← Nat.add_assoc]
    omega
  simp only [hb, sum_add_distrib]
  omega

/-- Summing over the second coordinates of the triples. -/
private theorem sum_snd (hn : 3 ≤ n) (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (F : ℕ → ℕ) :
    ((colorTriples n es).map fun t => F t.2.1).sum =
      2 * ∑ i ∈ range (3 * n * es.length), F i +
        3 * ∑ j ∈ range (es.length * (n + 1)), F (3 * n * es.length + j) := by
  have hport : ∀ c, ((portTriples n es c).map fun t => F t.2.1).sum =
      ∑ e ∈ range es.length, (F (3 * n * es.length + e * (n + 1) + c) +
        F (3 * n * es.length + e * (n + 1) + c) +
        ∑ d ∈ range (n - 2), F (3 * n * es.length + e * (n + 1) + 3 + d)) := by
    intro c
    simp only [portTriples, sum_map_flatMap_range, List.map_map, sum_map_range,
      Function.comp_def]
    rw [sum_comm]
    refine sum_congr rfl fun e he => ?_
    have hm : es.getD e (0, 0) ∈ es := by
      rw [List.getD_eq_getElem _ _ (mem_range.mp he)]; exact List.getElem_mem _
    obtain ⟨h1, h2, h3⟩ := hes _ hm
    rw [← sum_ends h1 h2 h3 _ _ fun d => F (3 * n * es.length + e * (n + 1) + 3 + d)]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> rfl
  have hrot : ∀ c, ∑ v ∈ range n, ∑ e ∈ range es.length,
      F (3 * ((e + 1) % es.length * n + v) + c) =
      ∑ v ∈ range n, ∑ e ∈ range es.length, F (3 * (e * n + v) + c) :=
    fun c => sum_congr rfl fun v _ => sum_rotate (fun e => F (3 * (e * n + v) + c)) _
  simp only [colorTriples, List.map_append, List.sum_append, hport, freeTriples, passTriples,
    absorbTriples, sum_map_flatMap_range, List.map_map, sum_map_range, Function.comp_def, hrot]
  have hg := sum_grid F n es.length
  rw [sum_blocks_tail]
  have hb : ∀ e, ∑ r ∈ range (n + 1), F (3 * n * es.length + e * (n + 1) + r) =
      F (3 * n * es.length + e * (n + 1) + 0) + F (3 * n * es.length + e * (n + 1) + 1) +
        F (3 * n * es.length + e * (n + 1) + 2) +
        ∑ d ∈ range (n - 2), F (3 * n * es.length + e * (n + 1) + 3 + d) := by
    intro e
    rw [sum_block_split (fun r => F (3 * n * es.length + e * (n + 1) + r)) hn]
    simp only [← Nat.add_assoc]
  simp only [hb, sum_add_distrib]
  omega

/-- Summing over the third coordinates of the triples. -/
private theorem sum_thd (F : ℕ → ℕ) :
    ((colorTriples n es).map fun t => F t.2.2).sum =
      2 * ∑ i ∈ range (3 * n * es.length), F i +
        3 * ∑ j ∈ range (es.length * (n + 1)), F (3 * n * es.length + j) := by
  have hport : ∀ c, ((portTriples n es c).map fun t => F t.2.2).sum =
      ∑ v ∈ range n, ∑ e ∈ range es.length, F (3 * (e * n + v) + c) := by
    intro c
    simp only [portTriples, sum_map_flatMap_range, List.map_map, sum_map_range,
      Function.comp_def]
    refine sum_congr rfl fun v _ => sum_congr rfl fun e _ => ?_
    split_ifs <;> rfl
  simp only [colorTriples, List.map_append, List.sum_append, hport, freeTriples, passTriples,
    absorbTriples, sum_map_flatMap_range, List.map_map, sum_map_range, Function.comp_def]
  have hg := sum_grid F n es.length
  rw [sum_blocks_tail]
  have hb : ∀ e, ∑ r ∈ range (n + 1), F (3 * n * es.length + e * (n + 1) + r) =
      ∑ v ∈ range n, F (3 * n * es.length + e * (n + 1) + v) +
        F (3 * n * es.length + e * (n + 1) + n) := fun e => sum_range_succ _ _
  have hs : ∑ v ∈ range n, ∑ e ∈ range es.length, F (3 * n * es.length + e * (n + 1) + v) =
      ∑ e ∈ range es.length, ∑ v ∈ range n, F (3 * n * es.length + e * (n + 1) + v) := sum_comm
  simp only [hb, sum_add_distrib, hs]
  omega

/-- Bounds and multiplicities of a coordinate, from its summation rule. -/
private theorem coord_counts {l : List (ℕ × ℕ × ℕ)} {f : ℕ × ℕ × ℕ → ℕ} {a b : ℕ}
    (h : ∀ F : ℕ → ℕ, (l.map fun t => F (f t)).sum =
      2 * ∑ i ∈ range a, F i + 3 * ∑ j ∈ range b, F (a + j)) :
    (∀ t ∈ l, f t < a + b) ∧
      ∀ i < a + b, (l.filter fun t => decide (f t = i)).length = if i < a then 2 else 3 := by
  constructor
  · intro t ht
    by_contra hlt
    have h0 := h fun x => if a + b ≤ x then 1 else 0
    have e1 : ∑ i ∈ range a, (if a + b ≤ i then 1 else 0) = 0 :=
      sum_eq_zero fun i hi => ite_eq_right (by have := mem_range.mp hi; omega)
    have e2 : ∑ j ∈ range b, (if a + b ≤ a + j then 1 else 0) = 0 :=
      sum_eq_zero fun i hi => ite_eq_right (by have := mem_range.mp hi; omega)
    simp only [e1, e2, Nat.mul_zero, Nat.add_zero, List.sum_eq_zero_iff] at h0
    have := h0 _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
    rw [ite_eq_left (by omega)] at this
    exact absurd this (by omega)
  · intro i hi
    rw [← List.countP_eq_length_filter, countP_eq_sum]
    simp only [decide_eq_true_eq]
    rw [h fun x => if x = i then 1 else 0, sum_ite_eq' (range a)]
    by_cases hia : i < a
    · rw [ite_eq_left (mem_range.mpr hia), ite_eq_left hia,
        sum_eq_zero fun j _ => ite_eq_right (by omega)]
      omega
    · have e : ∑ j ∈ range b, (if a + j = i then 1 else 0) = 1 := by
        rw [sum_eq_single_of_mem (i - a) (mem_range.mpr (by omega))
          fun j _ hj => ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [ite_eq_right (by simpa using hia), ite_eq_right hia, e]
      omega

/-- Bounds and multiplicities of the coordinates of `colorTriples` for at least three vertices and
edges that join different vertices below `n`: each coordinate is below `(4 * n + 1) * es.length`,
and takes every value below `3 * n * es.length` twice and every other value three times. -/
private theorem colorTriples_counts (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∀ t ∈ colorTriples n es, t.1 < (4 * n + 1) * es.length ∧
        t.2.1 < (4 * n + 1) * es.length ∧ t.2.2 < (4 * n + 1) * es.length) ∧
      (∀ i < (4 * n + 1) * es.length, ((colorTriples n es).filter
        (fun t => decide (t.1 = i))).length = if i < 3 * n * es.length then 2 else 3) ∧
      (∀ j < (4 * n + 1) * es.length, ((colorTriples n es).filter
        (fun t => decide (t.2.1 = j))).length = if j < 3 * n * es.length then 2 else 3) ∧
      ∀ k < (4 * n + 1) * es.length, ((colorTriples n es).filter
        (fun t => decide (t.2.2 = k))).length = if k < 3 * n * es.length then 2 else 3 := by
  have hq : (4 * n + 1) * es.length = 3 * n * es.length + es.length * (n + 1) := by ring
  obtain ⟨b1, c1⟩ := coord_counts (sum_fst hn hes)
  obtain ⟨b2, c2⟩ := coord_counts (sum_snd hn hes)
  obtain ⟨b3, c3⟩ := coord_counts (sum_thd (n := n) (es := es))
  rw [hq]
  exact ⟨fun t ht => ⟨b1 t ht, b2 t ht, b3 t ht⟩, c1, c2, c3⟩

end Triples

/-! ### Numbers written in unary -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

section Unary

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- A number that a polynomial-time map writes in unary. Loop bounds, lengths and dates of the
reduction are of this kind, which keeps them polynomially bounded. -/
private def Unary (g : α → ℕ) : Prop := PolyRaw fun a => List.replicate (g a) true

private theorem Unary.raw {g : α → ℕ} (hg : Unary g) : PolyRaw g :=
  (PolyRaw.comp hg PolyRaw.length).congr fun _ => List.length_replicate

private theorem Unary.len {l : α → List β} (hl : PolyRaw l) : Unary fun a => (l a).length :=
  (PolyRaw.listMap (f := fun _ _ => true) hl (PolyRaw.const true)).congr fun _ => by simp

private theorem Unary.const (c : ℕ) : Unary fun _ : α => c := PolyRaw.const _

private theorem Unary.comp {f : α → β} {g : β → ℕ} (hg : Unary g) (hf : PolyRaw f) :
    Unary fun a => g (f a) := PolyRaw.comp hf hg

private theorem Unary.congr {f g : α → ℕ} (hf : Unary f) (h : ∀ a, f a = g a) : Unary g :=
  PolyRaw.congr hf fun a => by rw [h]

/-- A binary number bounded by a unary one can be written in unary. -/
private theorem Unary.of_le {g h : α → ℕ} (hh : Unary h) (hg : PolyRaw g) (hle : ∀ a, g a ≤ h a) :
    Unary g := by
  obtain ⟨F, hF, hFe⟩ := hh
  obtain ⟨r, hr⟩ := IsPolyTime.length_bound hF
  refine (Unary.len (PolyRaw.range hg r fun a => (hle a).trans ?_)).congr
    fun _ => List.length_range
  have h1 := hr (bitEncode a)
  have h2 := PolyRaw.length_le_encode_list (List.replicate (h a) true)
  rw [hFe] at h1
  rw [List.length_replicate] at h2
  exact h2.trans h1

private theorem Unary.add {f g : α → ℕ} (hf : Unary f) (hg : Unary g) : Unary fun a => f a + g a :=
  (PolyRaw.append hf hg).congr fun _ => List.replicate_append_replicate

private theorem Unary.mul {f g : α → ℕ} (hf : Unary f) (hg : Unary g) : Unary fun a => f a * g a :=
  (Unary.len (PolyRaw.listFlatMap (f := fun a _ => List.replicate (g a) true) hf
    (hg.comp PolyRaw.fst))).congr fun _ => by simp [List.length_flatMap]

private theorem Unary.sub {f g : α → ℕ} (hf : Unary f) (hg : PolyRaw g) :
    Unary fun a => f a - g a :=
  hf.of_le (hf.raw.natSub hg) fun _ => Nat.sub_le _ _

private theorem Unary.half {f : α → ℕ} (hf : Unary f) : Unary fun a => f a / 2 :=
  hf.of_le (hf.raw.natDiv (PolyRaw.const 2)) fun _ => Nat.div_le_self _ _

private theorem Unary.ite {c : α → Bool} {f g : α → ℕ} (hc : PolyRaw c) (hf : Unary f)
    (hg : Unary g) : Unary fun a => if c a then f a else g a :=
  (PolyRaw.ite hc hf hg).congr fun _ => (apply_ite (List.replicate · true) _ _ _).symm

/-- Loops over an initial segment of a unary number, the counter being passed in unary. -/
private theorem Unary.loop {g : α → ℕ} {f : α → ℕ → List γ} (hg : Unary g)
    (hf : PolyRaw fun p : α × List Bool => f p.1 p.2.length) :
    PolyRaw fun a => (List.range (g a)).flatMap (f a) := by
  have hc : PolyRaw fun a => (List.range (g a)).map fun i =>
      List.replicate (i - (i - g a)) true :=
    PolyRaw.listMap ((PolyRaw.comp hg PolyRaw.rangeLength).congr fun _ => by simp)
      ((hg.comp PolyRaw.fst).of_le
        (PolyRaw.snd.natSub (PolyRaw.snd.natSub (PolyRaw.comp PolyRaw.fst hg.raw)))
        fun _ => by omega)
  refine (PolyRaw.listFlatMap (f := fun a (u : List Bool) => f a u.length) hc hf).congr
    fun a => ?_
  rw [List.flatMap_map]
  refine List.flatMap_congr fun i hi => ?_
  have := List.mem_range.mp hi
  rw [List.length_replicate, show i - (i - g a) = i by omega]

private theorem Unary.loopMap {g : α → ℕ} {f : α → ℕ → γ} (hg : Unary g)
    (hf : PolyRaw fun p : α × List Bool => f p.1 p.2.length) :
    PolyRaw fun a => (List.range (g a)).map (f a) :=
  (hg.loop (f := fun a i => [f a i]) (PolyRaw.singleton hf)).congr fun _ =>
    List.map_eq_flatMap.symm

end Unary

/-! ### The scheduling instance in polynomial time -/

section Encoder

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

/-- Dropping elements of a list. -/
private theorem polyDrop {l : α → List β} {k : α → ℕ} (hl : PolyRaw l) (hk : PolyRaw k) :
    PolyRaw fun a => (l a).drop (k a) := by
  have h : ∀ (L : List β) (n k : ℕ),
      (L.zipIdx n).flatMap (fun x => if x.2 < k then [] else [x.1]) = L.drop (k - n) := by
    intro L
    induction L with
    | nil => simp
    | cons b L ih =>
      intro n k
      rw [List.zipIdx_cons, List.flatMap_cons, ih]
      by_cases hn : n < k
      · rw [show k - n = (k - (n + 1)) + 1 by omega]
        simp [hn]
      · rw [show k - n = 0 by omega, show k - (n + 1) = 0 by omega]
        simp [hn]
  have hlt : PolyRaw fun p : α × (β × ℕ) => decide (p.2.2 < k p.1) :=
    PolyRaw.comp (PolyRaw.pair PolyRaw.snd_snd (PolyRaw.comp PolyRaw.fst hk)) PolyRaw.natLt
  exact (PolyRaw.listFlatMapIdx (f := fun a x => if x.2 < k a then [] else [x.1]) hl
    ((PolyRaw.ite hlt PolyRaw.nil (PolyRaw.singleton PolyRaw.snd_fst)).congr
      fun p => by simp)).congr fun a => by rw [h, Nat.sub_zero]

/-- A packing instance in unary: the number of bins, the target and the items. -/
private abbrev Data := List Bool × List Bool × List (List Bool)

/-- Number of bins. -/
private abbrev Data.p (t : Data) : ℕ := t.1.length
/-- Target of a bin. -/
private abbrev Data.B (t : Data) : ℕ := t.2.1.length
/-- Items. -/
private abbrev Data.as (t : Data) : List ℕ := t.2.2.map List.length

/-- The job of a given kind. -/
private abbrev jobOf (t : Data) (g : Tag) : List ℕ × ℕ × ℕ :=
  (List.replicate (mach t.p t.B t.as) 1, window t.p t.B t.as g)

variable {d : α → Data} (hd : PolyRaw d)

include hd

private theorem unary_p : Unary fun a => (d a).p := Unary.len (PolyRaw.comp hd PolyRaw.fst)

private theorem unary_length : Unary fun a => (d a).as.length :=
  (Unary.len (PolyRaw.comp hd PolyRaw.snd_snd)).congr fun _ => (List.length_map _).symm

private theorem unary_drop_sum {i : α → ℕ} (hi : PolyRaw i) :
    Unary fun a => ((d a).as.drop (i a)).sum :=
  (Unary.len (PolyRaw.comp (polyDrop (PolyRaw.comp hd PolyRaw.snd_snd) hi)
    PolyRaw.flatten)).congr fun _ => by rw [List.length_flatten, List.map_drop]

private theorem unary_lift : Unary fun a => lift (d a).as :=
  ((unary_drop_sum hd (PolyRaw.const 0)).congr fun _ => by rw [List.drop_zero]).add (.const 1)

private theorem unary_target : Unary fun a => target (d a).B (d a).as :=
  (Unary.len (PolyRaw.comp (g := fun t : Data => t.2.1) hd PolyRaw.snd_fst)).add
    ((Unary.const 4).mul (unary_lift hd))

private theorem unary_phase {i : α → ℕ} (hi : PolyRaw i) : Unary fun a => phase (d a).as (i a) :=
  (unary_drop_sum hd hi).add (((unary_length hd).sub hi).mul (unary_lift hd))

private theorem unary_mach : Unary fun a => mach (d a).p (d a).B (d a).as :=
  ((((Unary.const 2).mul (unary_phase hd (PolyRaw.const 0))).add (unary_target hd)).add
    (unary_length hd)).add ((Unary.const 2).mul (unary_p hd))

private theorem unary_hole (b : ℕ) : Unary fun a => hole (d a).p (d a).B (d a).as b :=
  (((unary_mach hd).sub (unary_target hd).raw).add (.const b)).half

/-- A job without slack that starts at slot `o` of day `n`. -/
private theorem poly_job {n o : α → ℕ} (hn : Unary n) (ho : Unary o) :
    PolyRaw fun a => (List.replicate (mach (d a).p (d a).B (d a).as) 1,
      n a * mach (d a).p (d a).B (d a).as + o a,
      n a * mach (d a).p (d a).B (d a).as + o a + mach (d a).p (d a).B (d a).as) :=
  have hs := (hn.mul (unary_mach hd)).add ho
  PolyRaw.pair ((PolyRaw.listMap (f := fun _ _ => 1) (unary_mach hd) (PolyRaw.const 1)).congr
    fun _ => by simp) (PolyRaw.pair hs.raw (hs.add (unary_mach hd)).raw)

private theorem poly_u {i t : α → ℕ} (hi : PolyRaw i) (ht : Unary t) :
    PolyRaw fun a => jobOf (d a) (.u (i a) (t a)) :=
  poly_job hd ht ((unary_mach hd).sub (unary_phase hd hi).raw)

private theorem poly_s {i t : α → ℕ} (hi : PolyRaw i) (ht : Unary t) :
    PolyRaw fun a => jobOf (d a) (.s (i a) (t a)) :=
  poly_job hd (ht.add (.const 1))
    ((unary_mach hd).sub (unary_phase hd (PolyRaw.comp hi PolyRaw.succ)).raw)

private theorem poly_meter {k : α → ℕ} (hk : Unary k) :
    PolyRaw fun a => jobOf (d a) (.meter (k a)) :=
  have h (c : ℕ) := (((Unary.const 2).mul hk).add (.const c)).mul (unary_mach hd)
  PolyRaw.pair ((PolyRaw.listMap (f := fun _ _ => 1) (unary_mach hd) (PolyRaw.const 1)).congr
    fun _ => by simp)
    (PolyRaw.pair (h 1).raw ((h 3).sub (unary_phase hd (PolyRaw.const 0)).raw).raw)

private theorem poly_lane {K ℓ : α → ℕ} (hK : PolyRaw K) (hℓ : Unary ℓ) :
    PolyRaw fun a => (lane (d a).p (K a) (ℓ a)).map (jobOf (d a)) := by
  have hf : PolyRaw fun q : α × List Bool => q.1 := PolyRaw.fst
  have hn : Unary fun q : α × List Bool => q.2.length := Unary.len PolyRaw.snd
  have hρ : Unary fun q : α × List Bool => if q.2.length < K q.1 then 0 else ℓ q.1 :=
    (Unary.ite (PolyRaw.comp (PolyRaw.pair hn.raw (PolyRaw.comp hf hK)) PolyRaw.natLt)
      (.const 0) (hℓ.comp hf)).congr fun q => by simp only [decide_eq_true_eq]
  refine ((((Unary.const 2).mul (unary_p hd)).add (.const 2)).loopMap
    (f := fun a n => jobOf (d a) (.bg n (if n < K a then 0 else ℓ a)))
    (poly_job (PolyRaw.comp hf hd) hn (hρ.add (.const 1)))).congr fun a => ?_
  rw [lane, List.map_map]
  rfl

private theorem poly_items : PolyRaw fun a => (List.range (d a).as.length).flatMap fun i =>
    (List.range (2 * (d a).p)).map (fun t => jobOf (d a) (.u i t)) ++
      (List.range (2 * (d a).p)).map fun t => jobOf (d a) (.s i t) := by
  have hf : PolyRaw fun q : α × List Bool => q.1 := PolyRaw.fst
  have hd' : PolyRaw fun q : (α × List Bool) × List Bool => d q.1.1 :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) hd
  have hi : PolyRaw fun q : (α × List Bool) × List Bool => q.1.2.length :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.length
  have ht : Unary fun q : (α × List Bool) × List Bool => q.2.length := Unary.len PolyRaw.snd
  have h2 : Unary fun q : α × List Bool => 2 * (d q.1).p :=
    ((Unary.const 2).mul (unary_p hd)).comp hf
  have hu : PolyRaw fun q : α × List Bool =>
      (List.range (2 * (d q.1).p)).map fun t => jobOf (d q.1) (.u q.2.length t) :=
    h2.loopMap (f := fun (q : α × List Bool) t => jobOf (d q.1) (.u q.2.length t))
      (poly_u hd' hi ht)
  have hs : PolyRaw fun q : α × List Bool =>
      (List.range (2 * (d q.1).p)).map fun t => jobOf (d q.1) (.s q.2.length t) :=
    h2.loopMap (f := fun (q : α × List Bool) t => jobOf (d q.1) (.s q.2.length t))
      (poly_s hd' hi ht)
  exact (unary_length hd).loop (f := fun a i =>
      (List.range (2 * (d a).p)).map (fun t => jobOf (d a) (.u i t)) ++
        (List.range (2 * (d a).p)).map fun t => jobOf (d a) (.s i t)) (PolyRaw.append hu hs)

/-- The scheduling instance is computed in polynomial time from the packing instance in unary. -/
private theorem poly_sched : PolyRaw fun a => sched (d a).p (d a).B (d a).as := by
  have hf : PolyRaw fun q : α × List Bool => q.1 := PolyRaw.fst
  have hd' := PolyRaw.comp hf hd
  have hk : Unary fun q : α × List Bool => q.2.length := Unary.len PolyRaw.snd
  have h2 := (Unary.const 2).mul (unary_p hd)
  have hm := (unary_p hd).loopMap (f := fun a k => jobOf (d a) (.meter k)) (poly_meter hd' hk)
  have hfull := (((unary_mach hd).sub (unary_length hd).raw).sub h2.raw).loop
    (f := fun a _ => (lane (d a).p 0 0).map (jobOf (d a)))
    (poly_lane hd' (PolyRaw.const 0) (.const 0))
  have hz := (unary_p hd).loop (f := fun a k =>
      (lane (d a).p (2 * k + 1) (hole (d a).p (d a).B (d a).as 1)).map (jobOf (d a)) ++
        (lane (d a).p (2 * k + 2) (hole (d a).p (d a).B (d a).as 0)).map (jobOf (d a)))
    (PolyRaw.append
      (poly_lane hd' (((Unary.const 2).mul hk).add (.const 1)).raw (unary_hole hd' 1))
      (poly_lane hd' (((Unary.const 2).mul hk).add (.const 2)).raw (unary_hole hd' 0)))
  refine PolyRaw.pair (unary_mach hd).raw (PolyRaw.pair ?_
    ((unary_length hd).mul (h2.sub (PolyRaw.const 1))).raw)
  refine (PolyRaw.append (PolyRaw.append (PolyRaw.append (poly_items hd) hm) hfull) hz).congr
    fun a => ?_
  simp only [tags, List.map_append, List.map_flatMap, List.map_map, Function.comp_def]

end Encoder

/-! ### The packing instance in polynomial time -/

section Source

variable {α : Type} [BitstringEncoding α]

/-- A number in unary. -/
private abbrev ones (v : ℕ) : List Bool := List.replicate v true

private theorem unary_binVal {q a b c d e : α → ℕ} (hq : Unary q) (ha : Unary a) (hb : Unary b)
    (hc : Unary c) (hd : Unary d) (he : Unary e) :
    Unary fun x => binVal (q x) (a x) (b x) (c x) (d x) (e x) :=
  have hR := (Unary.const 4).mul hq
  have h1 := (Unary.const 9).mul hR
  have h2 := h1.mul hR
  ((((ha.mul (h2.mul hR)).add (hb.mul h2)).add (hc.mul h1)).add (hd.mul (.const 9))).add he
    |>.congr fun _ => by simp only [binVal]; ring

/-- One real item and one or two dummies for each element. -/
private theorem poly_elements {q : α → ℕ} {cut : α → ℕ} (hq : Unary q) (hcut : PolyRaw cut)
    {A D : α → ℕ → ℕ} (hA : Unary fun p : α × List Bool => A p.1 p.2.length)
    (hD : Unary fun p : α × List Bool => D p.1 p.2.length) :
    PolyRaw fun a => ((List.range (q a)).flatMap fun i =>
      if i < cut a then [A a i, D a i] else [A a i, D a i, D a i]).map ones := by
  have hlt : PolyRaw fun p : α × List Bool => decide (p.2.length < cut p.1) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.length)
      (PolyRaw.comp PolyRaw.fst hcut)) PolyRaw.natLt
  have h := PolyRaw.ite hlt (PolyRaw.cons hA (PolyRaw.singleton hD))
    (PolyRaw.cons hA (PolyRaw.cons hD (PolyRaw.singleton hD)))
  refine (hq.loop (f := fun a i => if i < cut a then [ones (A a i), ones (D a i)]
    else [ones (A a i), ones (D a i), ones (D a i)]) (h.congr fun p => by simp)).congr fun a => ?_
  rw [List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  split_ifs <;> rfl

/-- The item of a triple, in unary. -/
private abbrev tripleOnes (q : ℕ) (t : ℕ × ℕ × ℕ) : List Bool :=
  ones (binVal q 64 t.2.2 t.2.1 t.1 1)

private theorem poly_triple {q x y z : α → ℕ} (hq : Unary q) (hx : Unary x) (hy : Unary y)
    (hz : Unary z) : PolyRaw fun a => tripleOnes (q a) (x a, y a, z a) :=
  unary_binVal hq (.const 64) hz hy hx (.const 1)

variable {n m q : α → ℕ} (hn : Unary n) (hm : Unary m) (hq : Unary q)

include hn hm

/-- The coordinate at which the block of an edge starts. -/
private theorem unary_block {e : α → ℕ} (he : Unary e) :
    Unary fun a => 3 * n a * m a + e a * (n a + 1) :=
  (((Unary.const 3).mul hn).mul hm).add (he.mul (hn.add (.const 1)))

omit hm in
/-- The coordinate of an edge position `e`, a vertex `v` and a colour `c`. -/
private theorem unary_cell (c : ℕ) {e v : α → ℕ} (he : Unary e) (hv : Unary v) :
    Unary fun a => 3 * (e a * n a + v a) + c :=
  ((Unary.const 3).mul ((he.mul hn).add hv)).add (.const c)

include hq

private theorem poly_free (c : ℕ) :
    PolyRaw fun a => (freeTriples (n a) (m a) c).map (tripleOnes (q a)) := by
  have hf : PolyRaw fun p : α × List Bool => p.1 := PolyRaw.fst
  have hb := unary_block (hn.comp hf) (hm.comp hf) (Unary.len (PolyRaw.snd (α := α)))
  refine (hm.loopMap (f := fun a e => tripleOnes (q a) (3 * n a * m a + e * (n a + 1) + 2,
    3 * n a * m a + e * (n a + 1) + c, 3 * n a * m a + e * (n a + 1) + n a))
    (poly_triple (hq.comp hf) (hb.add (.const 2)) (hb.add (.const c))
      (hb.add (hn.comp hf)))).congr fun a => ?_
  rw [freeTriples, List.map_map]
  rfl

omit hq in
/-- A family of triples indexed by a vertex and an edge position. -/
private theorem poly_grid {f : α → ℕ → ℕ → ℕ × ℕ × ℕ}
    (hf : PolyRaw fun p : (α × List Bool) × List Bool =>
      tripleOnes (q p.1.1) (f p.1.1 p.1.2.length p.2.length)) :
    PolyRaw fun a => ((List.range (n a)).flatMap fun v =>
      (List.range (m a)).map (f a v)).map (tripleOnes (q a)) := by
  refine (hn.loop (f := fun a v => (List.range (m a)).map fun e => tripleOnes (q a) (f a v e))
    ((hm.comp PolyRaw.fst).loopMap (f := fun (p : α × List Bool) e =>
      tripleOnes (q p.1) (f p.1 p.2.length e)) hf)).congr fun a => ?_
  rw [List.map_flatMap]
  exact List.flatMap_congr fun v _ => by rw [List.map_map]; rfl

private theorem poly_pass (c : ℕ) :
    PolyRaw fun a => (passTriples (n a) (m a) c).map (tripleOnes (q a)) := by
  have hf : PolyRaw fun p : (α × List Bool) × List Bool => p.1.1 :=
    PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hv : Unary fun p : (α × List Bool) × List Bool => p.1.2.length :=
    Unary.len (PolyRaw.comp PolyRaw.fst PolyRaw.snd)
  have he : Unary fun p : (α × List Bool) × List Bool => p.2.length := Unary.len PolyRaw.snd
  have hc := unary_cell (hn.comp hf) c he hv
  exact poly_grid (q := q) hn hm (f := fun a v e => (3 * (e * n a + v) + c, 3 * (e * n a + v) + c,
    3 * n a * m a + e * (n a + 1) + v))
    (poly_triple (hq.comp hf) hc hc ((unary_block (hn.comp hf) (hm.comp hf) he).add hv))

private theorem poly_absorb (c : ℕ) :
    PolyRaw fun a => (absorbTriples (n a) (m a) c).map (tripleOnes (q a)) := by
  have hf : PolyRaw fun p : (α × List Bool) × List Bool => p.1.1 :=
    PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hv : Unary fun p : (α × List Bool) × List Bool => p.1.2.length :=
    Unary.len (PolyRaw.comp PolyRaw.fst PolyRaw.snd)
  have he : Unary fun p : (α × List Bool) × List Bool => p.2.length := Unary.len PolyRaw.snd
  have hc := unary_cell (hn.comp hf) c he hv
  have hs : Unary fun p : (α × List Bool) × List Bool => (p.2.length + 1) % m p.1.1 :=
    (he.add (.const 1)).of_le (PolyRaw.comp (PolyRaw.pair (he.add (.const 1)).raw
      (hm.comp hf).raw) BinaryNatArith.natMod_raw) fun _ => Nat.mod_le _ _
  exact poly_grid (q := q) hn hm (f := fun a v e => (3 * (e * n a + v) + c,
    3 * ((e + 1) % m a * n a + v) + c, 3 * (e * n a + v) + c))
    (poly_triple (hq.comp hf) hc (unary_cell (hn.comp hf) c hs hv) hc)

/-- The place of the vertex `v` in the block of an edge with ends `uv`: `a` and `b` for the two
ends, and one place each, from `3` on, for the other vertices. -/
private abbrev port (a b v : ℕ) (uv : ℕ × ℕ) : ℕ :=
  if v = uv.1 then a else if v = uv.2 then b else 3 + dummyRank uv.1 uv.2 v

omit hn hm hq in
private theorem unary_port (a b : ℕ) {v : α → ℕ} {uv : α → ℕ × ℕ} (hv : Unary v)
    (huv : PolyRaw uv) : Unary fun x => port a b (v x) (uv x) := by
  have hu : PolyRaw fun x => (uv x).1 := PolyRaw.comp huv PolyRaw.fst
  have hw : PolyRaw fun x => (uv x).2 := PolyRaw.comp huv PolyRaw.snd
  have hbit {z : α → ℕ} (hz : PolyRaw z) :
      Unary fun x => if decide (z x < v x) then 1 else 0 :=
    Unary.ite (PolyRaw.comp (PolyRaw.pair hz hv.raw) PolyRaw.natLt) (.const 1) (.const 0)
  refine (Unary.ite (PolyRaw.comp (PolyRaw.pair hv.raw hu) PolyRaw.natEq) (.const a)
    (Unary.ite (PolyRaw.comp (PolyRaw.pair hv.raw hw) PolyRaw.natEq) (.const b)
      ((Unary.const 3).add ((hv.sub (hbit hu).raw).sub (hbit hw).raw)))).congr fun x => ?_
  simp only [decide_eq_true_eq, port, dummyRank]

/-- The triple of a vertex and an edge position with ends `uv`. -/
private abbrev portTriple (n m c v e : ℕ) (uv : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (3 * n * m + e * (n + 1) + port 0 1 v uv, 3 * n * m + e * (n + 1) + port c c v uv,
    3 * (e * n + v) + c)

private theorem poly_portTriple (c : ℕ) {v e : α → ℕ} {uv : α → ℕ × ℕ} (hv : Unary v)
    (he : Unary e) (huv : PolyRaw uv) :
    PolyRaw fun a => tripleOnes (q a) (portTriple (n a) (m a) c (v a) (e a) (uv a)) :=
  have hb := unary_block hn hm he
  poly_triple hq (hb.add (unary_port 0 1 hv huv)) (hb.add (unary_port c c hv huv))
    (unary_cell hn c he hv)

omit hm in
private theorem poly_port {es : α → List (ℕ × ℕ)} (hes : PolyRaw es) (c : ℕ) :
    PolyRaw fun a => (portTriples (n a) (es a) c).map (tripleOnes (q a)) := by
  have hm : Unary fun a => (es a).length := Unary.len hes
  have hf : PolyRaw fun p : (α × List Bool) × List Bool => p.1.1 :=
    PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hf' : PolyRaw fun p : ((α × List Bool) × List Bool) × (ℕ × ℕ) => p.1.1.1 :=
    PolyRaw.comp (f := fun p : ((α × List Bool) × List Bool) × (ℕ × ℕ) => p.1) PolyRaw.fst hf
  have hv : Unary fun p : ((α × List Bool) × List Bool) × (ℕ × ℕ) => p.1.1.2.length :=
    Unary.len (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd)
  have he : Unary fun p : ((α × List Bool) × List Bool) × (ℕ × ℕ) => p.1.2.length :=
    Unary.len (PolyRaw.comp PolyRaw.fst PolyRaw.snd)
  have hl : PolyRaw fun p : (α × List Bool) × List Bool =>
      ((es p.1.1).drop p.2.length).take 1 :=
    PolyRaw.comp (f := fun p : (α × List Bool) × List Bool => (es p.1.1, p.2.length))
      (PolyRaw.pair (PolyRaw.comp hf hes) (PolyRaw.comp PolyRaw.snd PolyRaw.length))
      PolyRaw.dropTakeOne
  have hbody := PolyRaw.listMap (f := fun (p : (α × List Bool) × List Bool) uv =>
      tripleOnes (q p.1.1) (portTriple (n p.1.1) (es p.1.1).length c p.1.2.length p.2.length uv))
    hl (poly_portTriple (hn.comp hf') (hm.comp hf') (hq.comp hf') c hv he PolyRaw.snd)
  refine (hn.loop (f := fun a v => (List.range (es a).length).flatMap fun e =>
      (((es a).drop e).take 1).map fun uv =>
        tripleOnes (q a) (portTriple (n a) (es a).length c v e uv))
    ((hm.comp PolyRaw.fst).loop (f := fun (p : α × List Bool) e =>
      (((es p.1).drop e).take 1).map fun uv =>
        tripleOnes (q p.1) (portTriple (n p.1) (es p.1).length c p.2.length e uv))
      hbody)).congr fun a => ?_
  rw [portTriples, List.map_flatMap]
  refine List.flatMap_congr fun v _ => ?_
  rw [List.map_map, List.map_eq_flatMap]
  refine List.flatMap_congr fun e he => ?_
  have hlt := List.mem_range.mp he
  rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons, List.take_zero, List.map_singleton,
    Function.comp_apply, List.getD_eq_getElem _ _ hlt]
  simp only [portTriple, port]
  split_ifs <;> simp only [Nat.add_assoc, Nat.add_zero]

end Source

section Data

variable {α : Type} [BitstringEncoding α]

/-- The packing instance of a graph, in unary. -/
private def dataOf (n : ℕ) (es : List (ℕ × ℕ)) : Data :=
  (ones ((9 * n + 3) * es.length), ones (binTarget ((4 * n + 1) * es.length)),
    (colorItems n es).map ones)

private theorem poly_dataOf {n : α → ℕ} {es : α → List (ℕ × ℕ)} (hn : Unary n) (hes : PolyRaw es) :
    PolyRaw fun a => dataOf (n a) (es a) := by
  have hm : Unary fun a => (es a).length := Unary.len hes
  have hq := (((Unary.const 4).mul hn).add (.const 1)).mul hm
  have hcut := ((Unary.const 3).mul hn).mul hm
  have hq' := hq.comp (PolyRaw.fst (β := List Bool))
  have h1 := hq'.sub (PolyRaw.const 1)
  have hd := h1.sub (PolyRaw.comp (PolyRaw.snd (α := α)) PolyRaw.length)
  let Q : α → ℕ := fun a => (4 * n a + 1) * (es a).length
  have hx := poly_elements (A := fun a i => binVal (Q a) 1 0 0 (Q a - 1 - i) 2)
    (D := fun a i => binVal (Q a) 1 0 0 (Q a - 1 - i) 1) hq hcut.raw
    (unary_binVal hq' (.const 1) (.const 0) (.const 0) hd (.const 2))
    (unary_binVal hq' (.const 1) (.const 0) (.const 0) hd (.const 1))
  have hy := poly_elements (A := fun a i => binVal (Q a) 4 0 (Q a - 1 - i) 0 2)
    (D := fun a i => binVal (Q a) 4 0 (Q a - 1 - i) 0 1) hq hcut.raw
    (unary_binVal hq' (.const 4) (.const 0) hd (.const 0) (.const 2))
    (unary_binVal hq' (.const 4) (.const 0) hd (.const 0) (.const 1))
  have hz := poly_elements (A := fun a i => binVal (Q a) 16 (Q a - 1 - i) 0 0 0)
    (D := fun a i => binVal (Q a) 16 (Q a - 1 - i) 0 0 2) hq hcut.raw
    (unary_binVal hq' (.const 16) hd (.const 0) (.const 0) (.const 0))
    (unary_binVal hq' (.const 16) hd (.const 0) (.const 0) (.const 2))
  have three {f : ℕ → α → List (List Bool)} (hf : ∀ c, PolyRaw (f c)) :
      PolyRaw fun a => (f 0 a ++ f 1 a) ++ f 2 a :=
    PolyRaw.append (PolyRaw.append (hf 0) (hf 1)) (hf 2)
  have ht := PolyRaw.append (PolyRaw.append (PolyRaw.append (three (poly_free hn hm hq))
    (three (poly_pass hn hm hq))) (three (poly_absorb hn hm hq))) (three (poly_port hn hq hes))
  have hp := (((Unary.const 9).mul hn).add (.const 3)).mul hm
  have hB := unary_binVal hq (.const 85) (hq.sub (PolyRaw.const 1)) (hq.sub (PolyRaw.const 1))
    (hq.sub (PolyRaw.const 1)) (.const 5)
  refine (PolyRaw.pair hp (PolyRaw.pair hB (PolyRaw.append (PolyRaw.append (PolyRaw.append hx hy)
    hz) ht))).congr fun a => ?_
  simp only [dataOf, colorItems, fourBinItems, xItems, yItems, zItems, tItems, colorTriples,
    binTarget, List.map_append, List.map_map]
  rfl

end Data

/-! ### The reduction -/

open Cslib.Complexity.Karp (edgeGraph encodeE)
open GraphColoring.Hardness (gad)

section Reduction

private theorem length_colorTriples (n : ℕ) (es : List (ℕ × ℕ)) :
    (colorTriples n es).length = (9 * n + 3) * es.length := by
  simp [colorTriples, freeTriples, passTriples, absorbTriples, portTriples, List.length_flatMap]
  ring

/-- For at least three vertices, at least one edge, and edges that join different vertices below
`n`, the packing instance of the graph has four items per bin, its items fill the bins, and it has
a packing exactly when the graph is 3-colourable. -/
private theorem colorItems_spec {n : ℕ} {es : List (ℕ × ℕ)} (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (colorItems n es).length = 4 * ((9 * n + 3) * es.length) ∧
      (colorItems n es).sum = (9 * n + 3) * es.length * binTarget ((4 * n + 1) * es.length) ∧
      ((edgeGraph n es).Colorable 3 ↔ ExactFourBin ((9 * n + 3) * es.length)
        (binTarget ((4 * n + 1) * es.length)) (colorItems n es)) := by
  obtain ⟨hb, hx, hy, hz⟩ := colorTriples_counts n es hn hes
  have hq : 1 ≤ (4 * n + 1) * es.length := by nlinarith
  have hc : 3 * n * es.length ≤ (4 * n + 1) * es.length := Nat.mul_le_mul_right _ (by omega)
  have hl : (colorTriples n es).length = 3 * ((4 * n + 1) * es.length) - 3 * n * es.length := by
    rw [length_colorTriples, ← Nat.mul_assoc, ← Nat.sub_mul]
    congr 1
    omega
  rw [← length_colorTriples]
  exact ⟨(fourBinItems_length_and_pos _ _ _ hq hc hl).1,
    fourBinItems_sum _ _ _ hq hc hl hb hx hy hz,
    (colorable_iff_threeDM n es hn hm hes).trans
      (threeDM_iff_exactFourBin _ _ _ hq hb hx hy hz)⟩

/-- The scheduling instance of a graph, or a fixed yes-instance when the graph has fewer than three
vertices or no edge. -/
private def graphImage (n : ℕ) (es : List (ℕ × ℕ)) : UnitOpenShopReleaseLateJobsInstance :=
  if 3 ≤ n ∧ es ≠ [] then
    sched ((9 * n + 3) * es.length) (binTarget ((4 * n + 1) * es.length)) (colorItems n es)
  else (1, [], 0)

/-- If the edges join different vertices below `n`, the decision on the image of the graph is its
3-colourability. -/
private theorem dec_graphImage {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    unitOpenShopReleaseLateJobsDec (bitEncode (graphImage n es)) = true ↔
      (edgeGraph n es).Colorable 3 := by
  simp only [unitOpenShopReleaseLateJobsDec, bitDecode_bitEncode, decide_eq_true_eq]
  unfold graphImage
  split_ifs with h
  · have hm : 1 ≤ es.length := List.length_pos_iff.mpr h.2
    obtain ⟨h1, h2, h3⟩ := colorItems_spec h.1 hm hes
    rw [and_iff_right (sched_wellFormed _ _ _),
      feasible_iff_exactFourBin (Nat.mul_pos (by omega) hm) h1 h2, h3]
  · refine iff_of_true ⟨⟨Nat.one_pos, by simp [UnitJobs]⟩, fun _ j => j.elim0,
      ⟨fun _ a => a.elim0, fun j => j.elim0, fun i => i.elim0⟩, fun _ j => j.elim0, by simp⟩ ?_
    rcases not_and_or.mp h with hn | hes'
    · exact ((edgeGraph n es).colorable_of_fintype).mono (by simp only [Fintype.card_fin]; omega)
    · rw [not_not] at hes'
      subst hes'
      exact ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun hadj => by simp [edgeGraph] at hadj⟩

private theorem poly_graphImage {α : Type} [BitstringEncoding α] {n : α → ℕ}
    {es : α → List (ℕ × ℕ)} (hn : Unary n) (hes : PolyRaw es) :
    PolyRaw fun a => graphImage (n a) (es a) := by
  have hs : PolyRaw fun a => sched ((9 * n a + 3) * (es a).length)
      (binTarget ((4 * n a + 1) * (es a).length)) (colorItems (n a) (es a)) :=
    (poly_sched (poly_dataOf hn hes)).congr fun a => by
      simp [dataOf, Data.p, Data.B, Data.as, Function.comp_def]
  have hc := PolyRaw.boolOp Bool.and
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 2) hn.raw) PolyRaw.natLt)
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.comp hes PolyRaw.length)) PolyRaw.natLt)
  refine (PolyRaw.ite hc hs (PolyRaw.const (1, [], 0))).congr fun a => ?_
  have hiff : (decide (2 < n a) && decide (0 < (es a).length)) = true ↔ 3 ≤ n a ∧ es a ≠ [] := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, List.length_pos_iff]
    exact Iff.rfl
  simp only [graphImage, hiff]

/-- A polynomial-time map sends the encoding of a graph with `n` vertices and edge list `es` to the
encoded scheduling instance of the graph with `n + 3 * es.length` vertices and edge list
`GraphColoring.Hardness.gad n es`. -/
private theorem exists_polyTime_graphImage : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ n es, f (encodeE n es) = bitEncode (graphImage (n + 3 * es.length) (gad n es)) := by
  have h3 : Unary fun a : List Bool × ℕ × List (ℕ × ℕ) × ℕ => 3 * a.1.length :=
    (Unary.const 3).mul (Unary.len PolyRaw.fst)
  have hv : PolyRaw fun a : List Bool × ℕ × List (ℕ × ℕ) × ℕ => a.2.1 := PolyRaw.snd_fst
  have hn : Unary fun a : List Bool × ℕ × List (ℕ × ℕ) × ℕ =>
      a.2.1 - (a.2.1 - 3 * a.1.length) :=
    h3.of_le (hv.natSub (hv.natSub h3.raw)) fun _ => by omega
  obtain ⟨G, hG, hGe⟩ := poly_graphImage hn (PolyRaw.comp PolyRaw.snd_snd PolyRaw.fst)
  refine ⟨fun x => G (delimit (bitEncode x) ++ GraphColoring.Transducer.convF x),
    (FrameLoop.polyPack MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode
      GraphColoring.Transducer.isPolyTime_convF).comp hG, fun n es => ?_⟩
  have h := hGe (encodeE n es, GraphColoring.Hardness.target n es)
  rw [PolyRaw.encode_pair, ← GraphColoring.Hardness.convF_encodeE] at h
  refine h.trans ?_
  have hlen : n + 3 * es.length ≤ 3 * (encodeE n es).length := by
    have : ∀ l : List (ℕ × ℕ), l.length ≤ (l.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])).length := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        simp only [List.length_append, List.length_cons]
        omega
    have := this es
    simp only [encodeE, List.length_append, List.length_replicate, List.length_cons] at this ⊢
    omega
  simp only [GraphColoring.Hardness.target]
  rw [show n + 3 * es.length - (n + 3 * es.length - 3 * (encodeE n es).length) =
    n + 3 * es.length by omega]

end Reduction

/-- **SAT reduces to OPEN SHOP `O|p_ij=1;r_i|ΣU_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Kravchenko (2000), as recorded in the Brucker-Knust
classification of scheduling problems. -/
public theorem satDec_polyManyOneRed_unitOpenShopReleaseLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitOpenShopReleaseLateJobsDec := by
  obtain ⟨f, hf, hfx⟩ := exists_polyTime_graphImage
  refine ⟨f ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he =>
      have h := (GraphColoring.Hardness.wellFormed_target hr).2 e he
      ⟨h.1, h.2.1, h.2.2.1⟩
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, hfx,
    Bool.eq_iff_iff, Cslib.Complexity.Karp.col3Dec_encodeE_eq_true, and_iff_right hr,
    dec_graphImage hg]
  exact (GraphColoring.Hardness.colorable_target_iff hb).symm

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopReleaseLateJobs
