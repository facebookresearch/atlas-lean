/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The iteration proof adapts MathlibExt.Computability.TuringMachine.Iteration.
Copyright 2026 Joshua Tan. Licensed under the Apache License, Version 2.0.
Authors: Joshua Tan, Adam Kiezun.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobsDefs

import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to `OMPT2|chains; p_ij = 1|ΣU_i`

`satDec_polyManyOneRed_multiprocessorTaskOpenShopChainsLateJobs` reduces SAT to the two-machine
MPT open shop with chains, unit times and the number of late jobs, through Karp's reduction to
CLIQUE.

The instance uses a single stage `μ_1 = {M_1}`. For a graph on `n` vertices whose `m` vertex
pairs are listed with their adjacency bits, and a target `k`, every vertex gets a chain of
`2 (m + 1)` unit jobs, two for each phase `j ≤ m`. In phase `0` the second job of every chain is
the marker; in phase `j ≥ 1` the second job is the marker of the two endpoints of pair `j - 1`
when that pair is not an edge, and the first job is the marker of every other vertex. Only the
markers have positive due dates (`2 k` in phase `0` and `k (2 j + 1) + 1` in phase `j`), and at
most `n · 2 (m + 1) - k (m + 1)` jobs may be late. A counting argument shows that a good schedule
keeps the markers of exactly `k` common chains on time in every phase, which makes those
vertices a clique.
-/


@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobs

open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopPrecedenceSchedule)
open MultiprocessorTaskOpenShopChainsTardiness (MultiprocessorTaskOpenShopChainsTardinessInstance
  dueDate)

open Cslib.Complexity.Karp (adjBits cliqueDec decodeKG decodeKG_eq_some_iff kgDec
  encodeKG kgDec_encodeKG_eq_true kgDec_of_decodeKG_eq_none pairs reduceClique
  satDec_eq_cliqueDec_reduceClique toGraph)
open MetaMathlibExt (BitstringEncoding)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode
  delimit length_delimit)

section Helpers

variable {n L : ℕ}

/-- The start time of the only stage determines the completion time. -/
private theorem singleStage_completion {σ : Fin n → Fin 1 → ℕ} (i : Fin n) :
    completionTime (fun _ _ => 1) σ i = σ i 0 + 1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro s _
    have hs : s = 0 := Subsingleton.elim _ _
    rw [hs]
  · exact Finset.le_sup (f := fun s => σ i s + 1) (Finset.mem_univ 0)

/-- A single shared unit stage schedules jobs at distinct times and respects the listed arcs. -/
private theorem singleStage_schedule (arcs : List (ℕ × ℕ)) (σ : Fin n → Fin 1 → ℕ) :
    IsMPTOpenShopPrecedenceSchedule [[0]] arcs σ ↔
      Function.Injective (fun i => σ i 0) ∧
        ∀ i j : Fin n, ((i : ℕ), (j : ℕ)) ∈ arcs → σ i 0 < σ j 0 := by
  let : Subsingleton (Fin ([[0]] : List (List ℕ)).length) :=
    inferInstanceAs (Subsingleton (Fin 1))
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j he
      by_contra hne
      have hj := h.1.2 i 0 j 0 (fun hpair => hne (congrArg Prod.fst hpair))
        ⟨0, by decide, by decide⟩
      have hmemI : σ i 0 ∈ Finset.Ico (σ i 0) (σ i 0 + 1) := by simp
      have hmemJ : σ i 0 ∈ Finset.Ico (σ j 0) (σ j 0 + 1) := by
        change σ i 0 = σ j 0 at he
        simpa only [he] using (by simp : σ j 0 ∈ Finset.Ico (σ j 0) (σ j 0 + 1))
      exact (Finset.disjoint_left.mp hj) hmemI hmemJ
    · intro i j hij
      have hp := h.2 i j hij 0
      change completionTime (fun _ _ => 1) σ i ≤ σ j 0 at hp
      rw [singleStage_completion] at hp
      exact hp
  · rintro ⟨hinj, harcs⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i s s' hn
      exact (hn (Subsingleton.elim _ _)).elim
    · intro i s j s' hn _
      have hs : s = 0 := Subsingleton.elim _ _
      have hs' : s' = 0 := Subsingleton.elim _ _
      subst s
      subst s'
      have hij : i ≠ j := fun h => hn (by simp [h])
      have ht : σ i 0 ≠ σ j 0 := fun h => hij (hinj h)
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_Ico] at hx hy
      omega
    · intro i j hij s
      have hs : s = 0 := Subsingleton.elim _ _
      rw [hs]
      change completionTime (fun _ _ => 1) σ i ≤ σ j 0
      rw [singleStage_completion]
      exact harcs i j hij

/-- A deadline of `d` permits at most `d` operations from disjoint chain prefixes. -/
private theorem sum_prefix_le (σ : Fin n → Fin L → ℕ)
    (hinj : Function.Injective (Function.uncurry σ)) (S : Finset (Fin n))
    (p : Fin n → ℕ) (d : ℕ) (hp : ∀ v ∈ S, p v ≤ L)
    (ht : ∀ v ∈ S, ∀ i : Fin L, (i : ℕ) < p v → σ v i < d) :
    ∑ v ∈ S, p v ≤ d := by
  classical
  let jobs := S.sigma fun v => Finset.range (p v)
  have hbound (x : Sigma fun _ : Fin n => ℕ) (hx : x ∈ jobs) : x.2 < L := by
    obtain ⟨hv, hi⟩ := Finset.mem_sigma.mp hx
    exact (Finset.mem_range.mp hi).trans_le (hp _ hv)
  let f (x : Sigma fun _ : Fin n => ℕ) : ℕ :=
    if h : x.2 < L then σ x.1 ⟨x.2, h⟩ else 0
  have hc : jobs.card ≤ (Finset.range d).card :=
    Finset.card_le_card_of_injOn f (by
      intro x hx
      obtain ⟨hv, hi⟩ := Finset.mem_sigma.mp hx
      simpa [f, hbound x hx] using
        (Finset.mem_range.mpr (ht x.1 hv ⟨x.2, hbound x hx⟩ (Finset.mem_range.mp hi)))) (by
      intro x hx y hy hxy
      have h : (x.1, (⟨x.2, hbound x hx⟩ : Fin L)) =
          (y.1, (⟨y.2, hbound y hy⟩ : Fin L)) :=
        hinj (by simpa [f, hbound x hx, hbound y hy] using hxy)
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg (fun z => z.2.val) h
      obtain ⟨x, a⟩ := x
      obtain ⟨y, b⟩ := y
      change x = y at h₁
      change a = b at h₂
      subst y
      subst b
      rfl)
  simpa [jobs, Finset.card_sigma] using hc

/-- A marker completed by a deadline forces the whole preceding chain prefix to fit. -/
private theorem prefix_before (σ : Fin n → Fin L → ℕ)
    (hσ : ∀ v, StrictMono (σ v)) {v : Fin n} {m : Fin L} {d : ℕ} (hm : σ v m < d)
    {i : Fin L} (hi : (i : ℕ) < m.val + 1) : σ v i < d :=
  ((hσ v).monotone (Nat.lt_succ_iff.mp hi)).trans_lt hm

/-- A deadline with room for fewer than `k + 1` full prefixes admits at most `k` markers. -/
private theorem marker_card_le (σ : Fin n → Fin L → ℕ)
    (hinj : Function.Injective (Function.uncurry σ))
    (hσ : ∀ v, StrictMono (σ v)) (m : Fin n → Fin L) (d b k : ℕ)
    (hb : ∀ v, b ≤ (m v).val + 1) (hd : d < (k + 1) * b) :
    (Finset.univ.filter fun v => σ v (m v) < d).card ≤ k := by
  let S := Finset.univ.filter fun v => σ v (m v) < d
  have hs := sum_prefix_le σ hinj S (fun v => (m v).val + 1) d
    (fun v _ => (m v).isLt)
    (fun v hv _ hi => prefix_before σ hσ (Finset.mem_filter.mp hv).2 hi)
  have hl : S.card * b ≤ ∑ v ∈ S, ((m v).val + 1) := by
    simpa using Finset.sum_le_sum (s := S) (fun v _ => hb v)
  by_contra! hn
  exact (Nat.not_le_of_lt hd)
    ((Nat.mul_le_mul_right b (Nat.succ_le_of_lt hn)).trans (hl.trans hs))

/-- If both rounds reach their quota, a previously reached prefix consumes capacity even when
its vertex misses the later deadline. -/
private theorem marker_set_eq (σ : Fin n → Fin L → ℕ)
    (hinj : Function.Injective (Function.uncurry σ)) (hσ : ∀ v, StrictMono (σ v))
    (first next : Fin n → Fin L) (d₀ d B b k : ℕ) (hle : d₀ ≤ d)
    (hfirst : ∀ v, B ≤ (first v).val + 1) (hnext : ∀ v, b ≤ (next v).val + 1)
    (hcap : d < k * b + B)
    (h₀ : (Finset.univ.filter fun v => σ v (first v) < d₀).card = k)
    (h₁ : (Finset.univ.filter fun v => σ v (next v) < d).card = k) :
    (Finset.univ.filter fun v => σ v (first v) < d₀) =
      (Finset.univ.filter fun v => σ v (next v) < d) := by
  let S := Finset.univ.filter fun v => σ v (first v) < d₀
  let T := Finset.univ.filter fun v => σ v (next v) < d
  apply Finset.eq_of_subset_of_card_le _ (h₁.trans h₀.symm).le
  intro v hv
  by_contra hn
  let p := fun w => if w = v then (first w).val + 1 else (next w).val + 1
  have hp (w : Fin n) : p w ≤ L := by
    unfold p
    split
    · exact (first w).isLt
    · exact (next w).isLt
  have hs := sum_prefix_le σ hinj (insert v T) p d (fun w _ => hp w) (by
    intro w hw i hi
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact (prefix_before σ hσ (Finset.mem_filter.mp hv).2
        (by simpa [p] using hi)).trans_le hle
    · have hwv : w ≠ v := fun h => hn (h ▸ hw)
      exact prefix_before σ hσ (Finset.mem_filter.mp hw).2 (by simpa [p, hwv] using hi))
  have hl : T.card * b ≤ ∑ w ∈ T, p w := by
    calc
      T.card * b = ∑ _ ∈ T, b := by simp
      _ ≤ ∑ w ∈ T, p w := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hwv : w ≠ v := fun h => hn (h ▸ hw)
        simpa [p, hwv] using hnext w
  rw [Finset.sum_insert hn] at hs
  change p v + (∑ w ∈ T, p w) ≤ d at hs
  have hvp : B ≤ p v := by simpa [p] using hfirst v
  have hcard : T.card = k := h₁
  rw [hcard] at hl
  omega

variable {r : ℕ}

private def marker (conflict : Fin (r + 1) → Fin n → Bool)
    (j : Fin (r + 1)) (v : Fin n) : Fin (2 * (r + 1)) :=
  ⟨2 * j.val + (if conflict j v then 1 else 0), by split <;> omega⟩

private theorem marker_val (conflict : Fin (r + 1) → Fin n → Bool)
    (j : Fin (r + 1)) (v : Fin n) :
    (marker conflict j v).val = 2 * j.val + (if conflict j v then 1 else 0) :=
  rfl

private def chainPhase (i : Fin (2 * (r + 1))) : Fin (r + 1) :=
  ⟨i.val / 2, by have := i.isLt; omega⟩

private theorem phase_marker (conflict : Fin (r + 1) → Fin n → Bool)
    (j : Fin (r + 1)) (v : Fin n) : chainPhase (marker conflict j v) = j := by
  apply Fin.ext
  change (marker conflict j v).val / 2 = j.val
  rw [marker_val]
  split <;> omega

private def deadline (k : ℕ) (j : Fin (r + 1)) : ℕ :=
  if j = 0 then 2 * k else k * (2 * j.val + 1) + 1

private def reached (σ : Fin n → Fin (2 * (r + 1)) → ℕ)
    (conflict : Fin (r + 1) → Fin n → Bool) (k : ℕ) (j : Fin (r + 1)) :
    Finset (Fin n) :=
  Finset.univ.filter fun v => σ v (marker conflict j v) < deadline k j

/-- A schedule that earns all available marker rewards identifies a size-`k` set with at most
one marked vertex for each conflict. -/
private theorem conflict_free_of_schedule (conflict : Fin (r + 1) → Fin n → Bool) (k : ℕ)
    (hfirst : ∀ v, conflict 0 v = true) (σ : Fin n → Fin (2 * (r + 1)) → ℕ)
    (hinj : Function.Injective (Function.uncurry σ)) (hσ : ∀ v, StrictMono (σ v))
    (hquota : k * (r + 1) ≤ ∑ j : Fin (r + 1), (reached σ conflict k j).card) :
    ∃ S : Finset (Fin n), S.card = k ∧
      ∀ j : Fin (r + 1), j ≠ 0 → (S.filter fun v => conflict j v).card ≤ 1 := by
  let R := reached σ conflict k
  have hcapZero : deadline k (0 : Fin (r + 1)) = 2 * k := by simp [deadline]
  have hbound (j : Fin (r + 1)) : (R j).card ≤ k := by
    by_cases hj : j = 0
    · subst j
      apply marker_card_le σ hinj hσ _ _ 2 k
      · intro v
        change 2 ≤ 2 * 0 + (if conflict 0 v then 1 else 0) + 1
        simp [hfirst]
      · rw [hcapZero, Nat.add_mul, Nat.mul_comm k 2]
        omega
    · let b := 2 * j.val + 1
      have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      apply marker_card_le σ hinj hσ _ _ b k
      · intro v
        dsimp [marker, b]
        omega
      · rw [deadline, ite_eq_right hj, Nat.add_mul]
        change k * b + 1 < k * b + 1 * b
        dsimp [b]
        omega
  have hcard (j : Fin (r + 1)) : (R j).card = k := by
    by_contra h
    have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin (r + 1))))
      (g := fun _ => k) (fun i _ => hbound i)
      ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hbound j) h⟩
    have hh : (∑ i : Fin (r + 1), (R i).card) < k * (r + 1) := by
      simpa [Nat.mul_comm] using hlt
    exact (not_lt_of_ge hquota) hh
  refine ⟨R 0, hcard 0, ?_⟩
  intro j hj
  let b := 2 * j.val + 1
  have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
  have hd : deadline k j = k * b + 1 := ite_eq_right hj
  have hb (v : Fin n) : b ≤ (marker conflict j v).val + 1 := by
    dsimp [marker, b]
    omega
  have heq : R 0 = R j := by
    apply marker_set_eq σ hinj hσ _ _ _ _ 2 b k _ _ hb _ (hcard 0) (hcard j)
    · rw [hcapZero, hd, Nat.mul_comm 2 k]
      have hh : k * 2 ≤ k * b := Nat.mul_le_mul_left k (by dsimp [b]; omega)
      omega
    · intro v
      change 2 ≤ 2 * 0 + (if conflict 0 v then 1 else 0) + 1
      simp [hfirst]
    · omega
  rw [heq]
  have hslots := sum_prefix_le σ hinj (R j) (fun v => (marker conflict j v).val + 1)
    (deadline k j) (fun v _ => (marker conflict j v).isLt)
    (fun v hv _ hi => prefix_before σ hσ (Finset.mem_filter.mp hv).2 hi)
  have hsum : (∑ v ∈ R j, ((marker conflict j v).val + 1)) =
      b * k + ((R j).filter fun v => conflict j v).card := by
    have hterm (v : Fin n) :
        (marker conflict j v).val + 1 = b + if conflict j v then 1 else 0 := by
      dsimp [marker, b]
      omega
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      hcard, Finset.sum_boole, Nat.mul_comm b]
    rfl
  rw [hsum, hd, Nat.mul_comm b k] at hslots
  omega

/-- Jobs assigned bounded offsets in an earlier block start before jobs in a later block. -/
private theorem block_lt {i j w u v : ℕ} (hij : i < j) (hu : u < w) :
    i * w + u < j * w + v := by
  have h := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hij)
  rw [Nat.succ_mul] at h
  omega

/-- Each round can enumerate the selected vertices with its marked vertex first. -/
private theorem exists_rank (conflict : Fin (r + 1) → Fin n → Bool)
    {S : Finset (Fin n)} {k : ℕ} (hS : S.card = k)
    (hfree : ∀ j : Fin (r + 1), j ≠ 0 → (S.filter fun v => conflict j v).card ≤ 1)
    (j : Fin (r + 1)) :
    ∃ e : S ≃ Fin k, j ≠ 0 → ∀ v : S, conflict j v → (e v).val = 0 := by
  classical
  let e := S.equivFinOfCardEq hS
  by_cases h : j ≠ 0 ∧ ∃ v : S, conflict j v
  · obtain ⟨hj, v, hv⟩ := h
    let z : Fin k := ⟨0, Nat.zero_lt_of_lt (e v).isLt⟩
    refine ⟨e.trans (Equiv.swap (e v) z), fun _ w hw => ?_⟩
    have hmem (u : S) (hu : conflict j u) : u.val ∈ S.filter (fun a => conflict j a) :=
      Finset.mem_filter.mpr ⟨u.property, hu⟩
    have hwv : w = v :=
      Subtype.ext (Finset.card_le_one.mp (hfree j hj) _ (hmem w hw) _ (hmem v hv))
    subst w
    change (Equiv.swap (e v) z (e v)).val = 0
    rw [Equiv.swap_apply_left]
  · exact ⟨e, fun hj v hv => (h ⟨hj, v, hv⟩).elim⟩

/-- An admissible vertex set yields a schedule meeting each marker quota. -/
private theorem schedule_of_conflict_free (conflict : Fin (r + 1) → Fin n → Bool)
    (k : ℕ) (hfirst : ∀ v, conflict 0 v = true) (S : Finset (Fin n)) (hS : S.card = k)
    (hfree : ∀ j : Fin (r + 1), j ≠ 0 → (S.filter fun v => conflict j v).card ≤ 1) :
    ∃ σ : Fin n → Fin (2 * (r + 1)) → ℕ,
      Function.Injective (Function.uncurry σ) ∧ (∀ v, StrictMono (σ v)) ∧
      k * (r + 1) ≤ ∑ j : Fin (r + 1), (reached σ conflict k j).card := by
  classical
  choose rank hrank using exists_rank conflict hS hfree
  let L := 2 * (r + 1)
  let σ (v : Fin n) (i : Fin L) : ℕ :=
    if h : v ∈ S then i.val * k + (rank (chainPhase i) ⟨v, h⟩).val
    else L * k + v.val * L + i.val
  have hslot {v : Fin n} (hv : v ∈ S) (i : Fin L) :
      σ v i = i.val * k + (rank (chainPhase i) ⟨v, hv⟩).val := dite_eq_left hv
  have hless {v : Fin n} (hv : v ∈ S) (i : Fin L) :
      σ v i < L * k := by
    rw [hslot hv]
    exact block_lt (v := 0) i.isLt (rank (chainPhase i) ⟨v, hv⟩).isLt |>.trans_le (by simp)
  have hlate {v : Fin n} (hv : v ∉ S) (i : Fin L) :
      L * k ≤ σ v i := by
    simp only [σ, dite_eq_right hv]
    omega
  refine ⟨σ, ?_, ?_, ?_⟩
  · rintro ⟨v, i⟩ ⟨w, j⟩ h
    change σ v i = σ w j at h
    by_cases hv : v ∈ S
    · by_cases hw : w ∈ S
      · rw [hslot hv, hslot hw] at h
        have he : i = j := by
          rcases lt_trichotomy i j with hij | he | hji
          · exact ((block_lt hij (rank (chainPhase i) ⟨v, hv⟩).isLt).ne h).elim
          · exact he
          · exact ((block_lt hji (rank (chainPhase j) ⟨w, hw⟩).isLt).ne h.symm).elim
        subst j
        have heq : rank (chainPhase i) ⟨v, hv⟩ = rank (chainPhase i) ⟨w, hw⟩ :=
          Fin.ext (Nat.add_left_cancel h)
        have hvw := congrArg Subtype.val ((rank (chainPhase i)).injective heq)
        exact Prod.ext hvw rfl
      · exact ((hless hv i).trans_le (hlate hw j)).ne h |>.elim
    · by_cases hw : w ∈ S
      · exact ((hless hw j).trans_le (hlate hv i)).ne h.symm |>.elim
      · simp only [σ, dite_eq_right hv, dite_eq_right hw, Nat.add_assoc] at h
        have h' := Nat.add_left_cancel h
        have he : v = w := by
          rcases lt_trichotomy v w with hvw | he | hwv
          · exact ((block_lt hvw i.isLt).ne h').elim
          · exact he
          · exact ((block_lt hwv j.isLt).ne h'.symm).elim
        subst w
        exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel h'))
  · intro v i j hij
    by_cases hv : v ∈ S
    · rw [hslot hv, hslot hv]
      exact block_lt hij (rank (chainPhase i) ⟨v, hv⟩).isLt
    · simp only [σ, dite_eq_right hv]
      exact Nat.add_lt_add_left hij _
  · have hsub (j : Fin (r + 1)) : S ⊆ reached σ conflict k j := by
      intro v hv
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hslot hv]
      have hphase := phase_marker conflict j v
      have hlt := (rank (chainPhase (marker conflict j v)) ⟨v, hv⟩).isLt
      by_cases hj : j = 0
      · subst j
        rw [deadline, ite_eq_left rfl]
        rw [marker_val]
        simp only [hfirst, ite_true, Fin.val_zero, Nat.mul_zero, Nat.zero_add]
        rw [Nat.one_mul, Nat.two_mul]
        omega
      · rw [deadline, ite_eq_right hj]
        cases hc : conflict j v
        · change (2 * j.val + (if conflict j v then 1 else 0)) * k +
            (rank (chainPhase (marker conflict j v)) ⟨v, hv⟩).val < k * (2 * j.val + 1) + 1
          simp only [hc, Bool.false_eq_true, ite_false, Nat.add_zero, Nat.mul_add, Nat.mul_one]
          rw [Nat.mul_comm k (2 * j.val)]
          omega
        · have hz := hrank j hj ⟨v, hv⟩ hc
          rw [hphase, hz, Nat.add_zero, Nat.mul_comm k]
          simp [marker_val, hc]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (r + 1))))
      (f := fun _ => k) (fun j _ => hS ▸ Finset.card_le_card (hsub j))
    simpa [Nat.mul_comm] using hsum

private def chainArcs (n L : ℕ) : List (ℕ × ℕ) :=
  ((List.range (n * L)).filter fun a => a + 1 < n * L && a % L + 1 < L).map
    fun a => (a, a + 1)

private theorem mem_chainArcs {a b : ℕ} :
    (a, b) ∈ chainArcs n L ↔ a + 1 < n * L ∧ a % L + 1 < L ∧ b = a + 1 := by
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hc' := (List.mem_filter.mp hc).2
    simpa using hc'
  · rintro ⟨ha, hl, rfl⟩
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      by simp [ha, hl]⟩, rfl⟩

private theorem chainArcs_wellFormed :
    F3UnitChainsLateJobs.ChainsWellFormed (n * L) (chainArcs n L) := by
  have step {a b : ℕ} (h : (a, b) ∈ chainArcs n L) : b = a + 1 := (mem_chainArcs.mp h).2.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (List.nodup_range.filter _).map (fun a b h => congrArg Prod.fst h)
  · rintro ⟨a, b⟩ hab
    obtain ⟨h, _, rfl⟩ := mem_chainArcs.mp hab
    exact ⟨by omega, h⟩
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    change a = c at h
    exact Prod.ext h (by rw [step hab, step hcd, h])
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    change b = d at h
    have h₁ := step hab
    have h₂ := step hcd
    exact Prod.ext (by omega) h
  · intro a ha
    have hlt : ∀ x y, Relation.TransGen (fun i j => (i, j) ∈ chainArcs n L) x y → x < y := by
      intro x y h
      induction h with
      | single h => rw [step h]; omega
      | tail _ h ih => rw [step h]; omega
    exact (lt_irrefl a) (hlt a a ha)

private theorem indexed_arc_iff (v w : Fin n) (i j : Fin L) :
    ((finProdFinEquiv (v, i)).val, (finProdFinEquiv (w, j)).val) ∈ chainArcs n L ↔
      w = v ∧ j.val = i.val + 1 := by
  have hmod : (i.val + L * v.val) % L = i.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  rw [mem_chainArcs]
  simp only [finProdFinEquiv_apply_val, hmod]
  constructor
  · rintro ⟨_, hi, he⟩
    let i' : Fin L := ⟨i.val + 1, hi⟩
    have h' : finProdFinEquiv (w, j) = finProdFinEquiv (v, i') := by
      apply Fin.ext
      simp only [finProdFinEquiv_apply_val]
      change j.val + L * w.val = i.val + 1 + L * v.val
      omega
    have hp := finProdFinEquiv.injective h'
    exact ⟨congrArg Prod.fst hp, congrArg (fun a => a.2.val) hp⟩
  · rintro ⟨hw, hj⟩
    subst w
    have hi : i.val + 1 < L := hj ▸ j.isLt
    have hbound := (finProdFinEquiv (v, j)).isLt
    rw [finProdFinEquiv_apply_val] at hbound
    change j.val + L * v.val < n * L at hbound
    exact ⟨by omega, hi, by omega⟩

private def markerDue (conflict : Fin (r + 1) → Fin n → Bool) (k : ℕ)
    (v : Fin n) (i : Fin (2 * (r + 1))) : ℕ :=
  let j : Fin (r + 1) := ⟨i.val / 2, by have := i.isLt; omega⟩
  if i = marker conflict j v then deadline k j else 0

private def chainInstance (conflict : Fin (r + 1) → Fin n → Bool) (k : ℕ) :
    MultiprocessorTaskOpenShopChainsTardinessInstance :=
  let L := 2 * (r + 1)
  (2, [[0]], List.ofFn fun a : Fin (n * L) =>
    let (v, i) := finProdFinEquiv.symm a
    ([1], markerDue conflict k v i), chainArcs n L, n * L - k * (r + 1))

private theorem chainInstance_length (conflict : Fin (r + 1) → Fin n → Bool) (k : ℕ) :
    (chainInstance conflict k).2.2.1.length = n * (2 * (r + 1)) :=
  List.length_ofFn

private def chainIndex (conflict : Fin (r + 1) → Fin n → Bool) (k : ℕ) :
    (Fin n × Fin (2 * (r + 1))) ≃ Fin (chainInstance conflict k).2.2.1.length :=
  finProdFinEquiv.trans (finCongr (chainInstance_length conflict k).symm)

private theorem chainIndex_val (conflict : Fin (r + 1) → Fin n → Bool) (k : ℕ)
    (p : Fin n × Fin (2 * (r + 1))) :
    (chainIndex conflict k p).val = (finProdFinEquiv p).val :=
  rfl

private theorem chainInstance_due (conflict : Fin (r + 1) → Fin n → Bool) (k : ℕ)
    (v : Fin n) (i : Fin (2 * (r + 1))) :
    dueDate (chainInstance conflict k) (chainIndex conflict k (v, i)) =
      markerDue conflict k v i := by
  unfold dueDate chainInstance
  rw [List.get_ofFn]
  have hcast : Fin.cast (chainInstance_length conflict k)
      (chainIndex conflict k (v, i)) = finProdFinEquiv (v, i) := Fin.ext rfl
  change ((fun p : Fin n × Fin (2 * (r + 1)) => markerDue conflict k p.1 p.2)
    (finProdFinEquiv.symm (Fin.cast (chainInstance_length conflict k)
      (chainIndex conflict k (v, i))))) = markerDue conflict k v i
  rw [hcast, Equiv.symm_apply_apply]

private theorem chainInstance_wellFormed (conflict : Fin (r + 1) → Fin n → Bool) (k : ℕ)
    (hn : 0 < n) : WellFormed (chainInstance conflict k) := by
  have hst : MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed 2 [[0]] := by
    unfold MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed
    decide
  have hj : UnitFlowShopPrecedenceMakespan.UnitJobs 1
      ((chainInstance conflict k).2.2.1.map Prod.fst) := by
    intro ps hps
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hps
    change x ∈ List.ofFn _ at hx
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
    change [1].length = 1 ∧ ∀ p ∈ [1], p = 1
    simp
  refine ⟨⟨rfl, hst, hj, ?_⟩, ?_⟩
  · rw [chainInstance_length]
    exact chainArcs_wellFormed
  · rw [chainInstance_length]
    exact Nat.mul_pos hn (by omega)

private theorem markerDue_marker (conflict : Fin (r + 1) → Fin n → Bool) (k : ℕ)
    (j : Fin (r + 1)) (v : Fin n) :
    markerDue conflict k v (marker conflict j v) = deadline k j := by
  change (if marker conflict j v = marker conflict (chainPhase (marker conflict j v)) v
    then deadline k (chainPhase (marker conflict j v)) else 0) = deadline k j
  rw [phase_marker, ite_eq_left rfl]

private theorem reached_card (conflict : Fin (r + 1) → Fin n → Bool) (k : ℕ)
    (t : Fin (chainInstance conflict k).2.2.1.length → ℕ) :
    (Finset.univ.filter fun a => t a < dueDate (chainInstance conflict k) a).card =
      ∑ j : Fin (r + 1),
        (reached (fun v i => t (chainIndex conflict k (v, i))) conflict k j).card := by
  classical
  let R := reached (fun v i => t (chainIndex conflict k (v, i))) conflict k
  change _ = ∑ j, (R j).card
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ => chainIndex conflict k (p.2, marker conflict p.1 p.2))
    ?_ ?_ ?_
  · intro p hp
    have hmem := (Finset.mem_sigma.mp hp).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [chainInstance_due, markerDue_marker]
    exact (Finset.mem_filter.mp hmem).2
  · rintro ⟨j, v⟩ _ ⟨j', v'⟩ _ h
    have he := (chainIndex conflict k).injective h
    have hv : v = v' := congrArg Prod.fst he
    have hm := congrArg Prod.snd he
    have hj : j = j' := by
      simpa only [phase_marker] using congrArg chainPhase hm
    subst j'
    subst v'
    rfl
  · intro a ha
    obtain ⟨⟨v, i⟩, rfl⟩ := (chainIndex conflict k).surjective a
    have ht := (Finset.mem_filter.mp ha).2
    rw [chainInstance_due] at ht
    have hi : i = marker conflict (chainPhase i) v := by
      by_contra hn
      have : markerDue conflict k v i = 0 := ite_eq_right hn
      rw [this] at ht
      exact Nat.not_lt_zero _ ht
    rw [hi, markerDue_marker] at ht
    refine ⟨⟨chainPhase i, v⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩, ?_⟩
    exact congrArg (fun x => chainIndex conflict k (v, x)) hi.symm

private theorem chain_schedule_iff (conflict : Fin (r + 1) → Fin n → Bool) (k : ℕ)
    (σ : Fin (chainInstance conflict k).2.2.1.length → Fin 1 → ℕ) :
    IsMPTOpenShopPrecedenceSchedule (chainInstance conflict k).2.1
        (chainInstance conflict k).2.2.2.1 σ ↔
      Function.Injective (fun p => σ (chainIndex conflict k p) 0) ∧
        ∀ v, StrictMono (fun i => σ (chainIndex conflict k (v, i)) 0) := by
  change IsMPTOpenShopPrecedenceSchedule [[0]] _ σ ↔ _
  rw [singleStage_schedule]
  constructor
  · rintro ⟨hinj, hprec⟩
    refine ⟨hinj.comp (chainIndex conflict k).injective, fun v => ?_⟩
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    apply hprec
    change ((chainIndex conflict k (v, i.castSucc)).val,
      (chainIndex conflict k (v, i.succ)).val) ∈ chainArcs n (2 * (r + 1))
    rw [chainIndex_val, chainIndex_val, indexed_arc_iff]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hinj, hmono⟩
    constructor
    · intro a b h
      obtain ⟨p, rfl⟩ := (chainIndex conflict k).surjective a
      obtain ⟨q, rfl⟩ := (chainIndex conflict k).surjective b
      exact congrArg (chainIndex conflict k) (hinj h)
    · intro a b hab
      obtain ⟨⟨v, i⟩, rfl⟩ := (chainIndex conflict k).surjective a
      obtain ⟨⟨w, j⟩, rfl⟩ := (chainIndex conflict k).surjective b
      change ((chainIndex conflict k (v, i)).val, (chainIndex conflict k (w, j)).val) ∈
        chainArcs n (2 * (r + 1)) at hab
      rw [chainIndex_val, chainIndex_val, indexed_arc_iff] at hab
      obtain ⟨hw, hij⟩ := hab
      subst w
      exact hmono v (by change i.val < j.val; omega)

private theorem chain_late_iff (conflict : Fin (r + 1) → Fin n → Bool) (k : ℕ) (hk : k ≤ n)
    (σ : Fin (chainInstance conflict k).2.2.1.length → Fin 1 → ℕ) :
    (Finset.univ.filter fun a => dueDate (chainInstance conflict k) a <
      completionTime (fun _ _ => 1) σ a).card ≤ (chainInstance conflict k).2.2.2.2 ↔
      k * (r + 1) ≤ ∑ j : Fin (r + 1),
        (reached (fun v i => σ (chainIndex conflict k (v, i)) 0) conflict k j).card := by
  classical
  let A := Fin (chainInstance conflict k).2.2.1.length
  let U : Finset A := Finset.univ
  let good (a : A) := σ a 0 < dueDate (chainInstance conflict k) a
  have htotal := Finset.card_filter_add_card_filter_not (s := U) good
  have hU : U.card = n * (2 * (r + 1)) := by simp [U, A, chainInstance_length]
  rw [hU] at htotal
  have hvalue := reached_card conflict k (fun a => σ a 0)
  have hlate (a : A) :
      dueDate (chainInstance conflict k) a < completionTime (fun _ _ => 1) σ a ↔
        ¬ good a := by
    rw [singleStage_completion]
    dsimp [good]
    omega
  simp_rw [hlate]
  change (U.filter fun a => ¬ good a).card ≤ n * (2 * (r + 1)) - k * (r + 1) ↔ _
  change (U.filter good).card = _ at hvalue
  have hquota : k * (r + 1) ≤ n * (2 * (r + 1)) := by
    calc
      k * (r + 1) ≤ n * (r + 1) := Nat.mul_le_mul_right _ hk
      _ ≤ n * (2 * (r + 1)) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- With a fixed stage and chain arcs, the late-job bound is equivalent to the conflict quotas. -/
private theorem chainInstance_feasible (conflict : Fin (r + 1) → Fin n → Bool)
    (k : ℕ) (hk : k ≤ n) (hfirst : ∀ v, conflict 0 v = true) :
    MultiprocessorTaskOpenShopChainsLateJobsFeasible (chainInstance conflict k) ↔
      ∃ S : Finset (Fin n), S.card = k ∧
        ∀ j : Fin (r + 1), j ≠ 0 → (S.filter fun v => conflict j v).card ≤ 1 := by
  constructor
  · rintro ⟨σ, hS, hlate⟩
    obtain ⟨hinj, hmono⟩ := (chain_schedule_iff conflict k σ).mp hS
    exact conflict_free_of_schedule conflict k hfirst
      (fun v i => σ (chainIndex conflict k (v, i)) (0 : Fin 1)) hinj hmono
      ((chain_late_iff conflict k hk σ).mp hlate)
  · rintro ⟨S, hS, hfree⟩
    obtain ⟨σ, hinj, hmono, hquota⟩ :=
      schedule_of_conflict_free conflict k hfirst S hS hfree
    let t (a : Fin (chainInstance conflict k).2.2.1.length) (_ : Fin 1) :=
      Function.uncurry σ ((chainIndex conflict k).symm a)
    have ht (p : Fin n × Fin (2 * (r + 1))) :
        t (chainIndex conflict k p) 0 = Function.uncurry σ p := by
      simp [t]
    refine ⟨t, (chain_schedule_iff conflict k t).mpr ⟨?_, ?_⟩,
      (chain_late_iff conflict k hk t).mpr ?_⟩
    · simpa only [ht] using hinj
    · intro v
      simp only [ht, Function.uncurry_apply_pair]
      exact hmono v
    · simpa only [ht, Function.uncurry_apply_pair] using hquota
section Emit

open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Word := List Bool

open Turing Function TM2Composition TM2Iteration

-- Iterate with a polynomial bound on intermediate words, allowing a whole
-- row of the output to be written in a single iteration.
private theorem polyLoop {f : Word → Word} (hf : IsPolyTime f) (p : Polynomial ℕ)
    (hp : ∀ b i, i ≤ (bitEncode b).length + 1 →
      (bitEncode (f^[i] b)).length ≤ p.eval (bitEncode b).length) :
    IsPolyTime (fun b => f^[(bitEncode b).length + 1] b) := by
  obtain ⟨h⟩ := hf
  let time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
    (h.time.comp p + Polynomial.C 4 * p + Polynomial.C 3)
  refine ⟨{ tm := iterTM h.tm (glue h h)
            inputAlphabet := h.inputAlphabet
            outputAlphabet := h.outputAlphabet
            time := time
            outputsFun := ?_ }⟩
  intro b
  apply Classical.choice
  let N := (bitEncode b).length
  let φ := glue h h
  have hN : (inp h b).length = N := by simp [inp, N, bitEncode]
  have P₁ := cnt_loop φ (inp h b) h.tm.initialState none (initList h.tm (inp h b)).stk [] []
    (initList_stk_self _)
  rw [update_initList_stk] at P₁
  have P₂ := rst_loop φ ((inp h b).reverse ++ []) h.tm.initialState none (fun _ => [])
    ((inp h b).reverse ++ [])
  have ht : ((inp h b).reverse ++ []).reverse ++ (fun _ => ([] : List (X h.tm))) h.tm.k₀ =
      inp h b := by simp
  rw [ht, update_nil_eq_initList] at P₂
  obtain ⟨s', hs', P₃⟩ := run_loop h (p.eval N) N b ((inp h b).reverse ++ [])
    (by simp [hN]) (hp b)
  refine ⟨⟨⟨s' + (2 * ((inp h b).reverse ++ []).length + 1) +
    (2 * (inp h b).length + 1), ?_⟩, ?_⟩⟩
  · change (flip bind (iterTM h.tm φ).step)^[_]
      (some (initList (iterTM h.tm φ) (inp h b))) =
      some (haltList (iterTM h.tm φ) (out h (f^[N + 1] b)))
    rw [initList_iterTM, haltList_iterTM]
    change (flip bind (TM2.step (prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (TM2.step (prog h.tm φ))),
      iterate_add_apply (flip bind (TM2.step (prog h.tm φ)))]
    erw [P₁, P₂]
    exact P₃
  · change _ ≤ time.eval N
    simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN,
      time, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    omega

private theorem polySelf : IsPolyTime (id : Word → Word) := by
  have h := polyScan (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()
  convert h using 1
  funext x
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, ← ih]

private def pack (x y : Word) := delimit x ++ y

private def nextArg (s : Word) :=
  pack (firstFrame s).tail (firstFrame (afterFrame s))

private def step (g : Word → Word) (s : Word) :=
  if (firstFrame s).isEmpty then s else
    pack (firstFrame s).tail (pack (firstFrame (afterFrame s))
      (g (nextArg s) ++ afterFrame (afterFrame s)))

private theorem polyStep {g : Word → Word} (hg : IsPolyTime g) :
    IsPolyTime (step g) := by
  have a := polyFirstFrame.comp polyTail
  have b := polyAfterFrame.comp polyFirstFrame
  exact polyIte (polyFirstFrame.comp polyIsEmpty) polySelf
    (polyPack a (polyPack b (polyAppend ((polyPack a b).comp hg)
      (polyAfterFrame.comp polyAfterFrame))))

private theorem polyRun {g : Word → Word} (hg : IsPolyTime g) :
    IsPolyTime (fun b => (step g)^[(bitEncode b).length + 1] b) := by
  obtain ⟨q, hq⟩ := hg.length_bound
  open Polynomial in
    refine polyLoop (polyStep hg)
      (C 3 * (Polynomial.X + (Polynomial.X + 1) * (q.comp (Polynomial.X + 1) + C 2))) ?_
  intro b i hi
  let n := (bitEncode b).length
  have bound (j : ℕ) :
      (nextArg ((step g)^[j] b)).length ≤ n + 1 ∧
      ((step g)^[j] b).length ≤ n + j * (q.eval (n + 1) + 2) := by
    induction j with
    | zero =>
      have hb := length_frames b
      have := length_frames (afterFrame b)
      simp [n, nextArg, pack, length_bitEncode_bits]
      omega
    | succ j ih =>
      rw [iterate_succ_apply', Nat.succ_mul]
      generalize (step g)^[j] b = s at *
      have h := (hq (nextArg s)).trans (eval_mono q ih.1)
      have hs := length_frames s
      have := length_frames (afterFrame s)
      unfold step
      split
      · exact ⟨ih.1, by omega⟩
      · constructor
        · have hh := ih.1
          simp [nextArg, pack] at hh ⊢
          omega
        · simp only [pack, List.length_append, length_delimit, List.length_tail]
          omega
  rw [length_bitEncode_bits]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_comp]
  exact Nat.mul_le_mul_left 3 ((bound i).2.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))


private def unary (n : ℕ) := List.replicate n true

private theorem run_eq (g : Word → Word) (x : Word) (n t : ℕ) (ht : n ≤ t) (a : Word) :
    afterFrame (afterFrame ((step g)^[t] (pack (unary n) (pack x a)))) =
      (List.range n).flatMap (fun i => g (pack (unary i) x)) ++ a := by
  induction n generalizing t a with
  | zero =>
    rw [iterate_fixed (show step g (pack (unary 0) (pack x a)) = _ from
      show step g (pack (unary 0) (pack x a)) = pack (unary 0) (pack x a) by
        simp [step, pack, unary])]
    simp [pack]
  | succ n ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [iterate_succ_apply, show step g (pack (unary (n + 1)) (pack x a)) =
          pack (unary n) (pack x (g (pack (unary n) x) ++ a)) by
            simp [step, nextArg, pack, unary, List.replicate_succ],
        ih t (by omega), List.range_succ]
      simp

variable {A : Type} {e : A → List Bool}

private def WordMap {β : Type} [BitstringEncoding β] (enc : A → Word) (f : A → β) :=
  ∃ g : Word → β, IsPolyTime g ∧ ∀ x, g (enc x) = f x

private def NumP (enc : A → Word) (n : A → ℕ) := WordMap enc (fun x => unary (n x))

private def ext (enc : A → Word) (p : A × ℕ) := pack (unary p.2) (enc p.1)

private theorem WordMap.map {f : A → Word} (h : WordMap e f)
    {β : Type} [BitstringEncoding β] {g : Word → β} (hg : IsPolyTime g) :
    WordMap e (fun x => g (f x)) := by
  obtain ⟨u, hu, he⟩ := h
  exact ⟨_, hu.comp hg, fun x => by simp [he]⟩

private theorem WordMap.up {β : Type} [BitstringEncoding β] {f : A → β}
    (h : WordMap e f) : WordMap (ext e) (fun x => f x.1) := by
  obtain ⟨u, hu, he⟩ := h
  exact ⟨_, polyAfterFrame.comp hu, fun x => by simp [ext, pack, he]⟩

private theorem NumP.up {n : A → ℕ} (h : NumP e n) :
    NumP (ext e) (fun x => n x.1) := WordMap.up h

private theorem indexP (enc : A → Word) : NumP (ext enc) Prod.snd :=
  ⟨_, polyFirstFrame, fun x => by simp [ext, pack]⟩

private theorem constP (enc : A → Word) (w : Word) : WordMap enc (fun _ => w) :=
  ⟨_, polyConst w, fun _ => rfl⟩

private theorem numConst (enc : A → Word) (n : ℕ) : NumP enc (fun _ => n) :=
  constP enc (unary n)

private theorem WordMap.app {f g : A → Word} (hf : WordMap e f) (hg : WordMap e g) :
    WordMap e (fun x => f x ++ g x) := by
  obtain ⟨_, hu, h⟩ := hf
  obtain ⟨_, hv, h'⟩ := hg
  exact ⟨_, polyAppend hu hv, fun x => by rw [h, h']⟩

private theorem WordMap.frame {f : A → Word} (hf : WordMap e f) :
    WordMap e (fun x => delimit (f x)) := hf.map polyDelimit

private theorem WordMap.cond {b : A → Bool} {f g : A → Word} (hb : WordMap e b)
    (hf : WordMap e f) (hg : WordMap e g) :
    WordMap e (fun x => if b x then f x else g x) := by
  obtain ⟨_, hu, h⟩ := hf
  obtain ⟨_, hv, h'⟩ := hg
  obtain ⟨_, hw, h''⟩ := hb
  exact ⟨_, polyIte hw hu hv, fun x => by rw [h, h', h'']⟩

private theorem NumP.loop {n : A → ℕ} (hn : NumP e n) {f : A × ℕ → Word}
    (hf : WordMap (ext e) f) :
    WordMap e (fun x => (List.range (n x)).flatMap fun i => f (x, i)) := by
  obtain ⟨u, hu, h⟩ := hn
  obtain ⟨g, hg, he⟩ := hf
  have hi := polyPack hu (polyPack polySelf (polyConst []))
  refine ⟨_, ((hi.comp (polyRun hg)).comp polyAfterFrame).comp polyAfterFrame, ?_⟩
  intro x
  simp only [comp_apply, h, id_eq]
  have hh (i : ℕ) : g (pack (unary i) (e x)) = f (x, i) := he (x, i)
  change afterFrame (afterFrame ((step g)^[_] (pack (unary (n x)) (pack (e x) [])))) = _
  rw [run_eq _ _ _ _ (by simp [length_bitEncode_bits, unary]; omega)]
  simp [hh]

open Computability TM2Program Cslib.Complexity in
private theorem polyBinary : IsPolyTime (fun x : Word => encodeNat x.length) := by
  apply Host.isPolyTime_reduction (c := PolynomialEncoding.UnaryNat.component false)
    (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨v, U, hr, ho, _⟩ := PolynomialEncoding.UnaryNat.run_raw x.length [] false S
    (by simp [S, TM2Program.cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨v, U, by simpa [S, PolynomialEncoding.UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩


open Computability

variable {m n : A → ℕ}

private theorem NumP.bin (h : NumP e n) :
    WordMap e (fun x => encodeNat (n x)) := by
  simpa [unary] using WordMap.map h polyBinary

private theorem NumP.lt (h : NumP e n) (k : NumP e m) :
    WordMap e (fun x => decide (n x < m x)) := by
  obtain ⟨_, hu, u⟩ := h.bin
  obtain ⟨_, hv, v⟩ := k.bin
  exact ⟨_, polyNatLt hu hv, fun x => by rw [u, v, decode_encodeNat, decode_encodeNat]⟩

private theorem NumP.add (h : NumP e n) (k : NumP e m) :
    NumP e (fun x => n x + m x) := by
  unfold NumP unary at *
  simpa only [List.replicate_add] using WordMap.app h k

private theorem NumP.mul (h : NumP e n) (k : NumP e m) :
    NumP e (fun x => n x * m x) := by
  have he (a b : ℕ) : (List.range a).flatMap (fun _ => unary b) = unary (a * b) := by
    induction a with
    | zero => simp [unary]
    | succ a ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, unary,
        List.replicate_add]
  change WordMap e (fun x => unary (n x * m x))
  simpa only [he] using h.loop (f := fun x => unary (m x.1)) k.up

private theorem NumP.sub (h : NumP e n) (k : NumP e m) :
    NumP e (fun x => n x - m x) := by
  have he (a b : ℕ) :
      (List.range a).flatMap (fun i => if decide (i < b) then ([] : Word) else [true]) =
        unary (a - b) := by
    induction a with
    | zero => simp [unary]
    | succ a ih =>
      rw [List.range_succ, List.flatMap_append, ih]
      by_cases hab : a < b
      · simp [hab, Nat.sub_eq_zero_of_le hab.le, Nat.sub_eq_zero_of_le hab]
      · rw [show a + 1 - b = a - b + 1 by omega]
        simp [hab, unary, List.replicate_add]
  change WordMap e (fun x => unary (n x - m x))
  simpa only [he] using h.loop (((indexP e).lt k.up).cond (constP _ []) (constP _ [true]))


private theorem codeFlat {α : Type} [BitstringEncoding α] (r : List ℕ) (f : ℕ → List α) :
    bitEncode (r.flatMap f) = r.flatMap fun i => bitEncode (f i) := by
  change (((r.flatMap f).map bitEncode).map delimit).flatten = _
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [List.flatMap_cons, List.map_append, List.map_append, List.flatten_append, ih,
      List.flatMap_cons]
    rfl

private theorem codeMap {α : Type} [BitstringEncoding α] (r : List ℕ) (f : ℕ → α) :
    bitEncode (r.map f) = r.flatMap fun i => delimit (bitEncode (f i)) := by
  change (((r.map f).map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

private theorem codePairs (a : ℕ) :
    bitEncode (pairs a) = (List.range a).flatMap fun i =>
      (List.range a).flatMap fun j =>
        if decide (i < a - 1 - j) then delimit (delimit (encodeNat i) ++ encodeNat (a - 1 - j))
        else [] := by
  have hr : (List.range a).reverse = (List.range a).map (fun j => a - 1 - j) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem_reverse]
  rw [pairs, codeFlat]
  refine congrArg (List.flatMap · (List.range a)) ?_
  funext i
  rw [codeMap]
  have he (l : List ℕ) :
      (l.filter (i < ·)).flatMap (fun j => delimit (bitEncode (i, j))) =
        l.flatMap (fun j => if decide (i < j) then
          delimit (delimit (encodeNat i) ++ encodeNat j) else []) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      by_cases h : i < j <;> simp [h, ih]
      rfl
  rw [he, hr, List.flatMap_map]

private theorem NumP.pairsCode (h : NumP e n) :
    WordMap e (fun x => bitEncode (pairs (n x))) := by
  simp only [codePairs]
  have j := ((h.up.up.sub (numConst _ 1)).sub (indexP (ext e)))
  have i := (indexP e).up
  exact h.loop (h.up.loop ((i.lt j).cond (i.bin.frame.app j.bin).frame (constP _ [])))

private def readPart (left : Bool) := scan (fun (q b : Bool) =>
  (q && b, if (if left then q && b else !q) then [b] else [])) (fun _ => []) true

private theorem readPart_eq (l : Bool) (a : ℕ) (r : Word) :
    readPart l (unary a ++ false :: r) = if l then unary a else r := by
  have rest (w : Word) : scan (fun (q b : Bool) =>
      (q && b, if (if l then q && b else !q) then [b] else [])) (fun _ => []) false w =
        if l then [] else w := by
    induction w with
    | nil => cases l <;> rfl
    | cons b w ih => cases l <;> simp [scan] at ih ⊢ <;> simp [ih]
  unfold readPart
  induction a with
  | zero => simpa only [unary, List.replicate_zero, List.nil_append, scan, Bool.and_false,
      Bool.not_true, ite_self, Bool.false_eq_true, ite_false, List.nil_append] using rest r
  | succ a ih =>
    rw [show unary (a + 1) = true :: unary a by simp [unary, List.replicate_succ],
      List.cons_append, scan]
    cases l <;> simp_all

private theorem polyPart (b : Bool) : IsPolyTime (readPart b) := polyScan _ _ _


private theorem polyBits : IsPolyTime (fun x : Word => bitEncode x) := by
  have h := polyScan (fun (_ : Unit) b => ((), delimit [b])) (fun _ => []) ()
  convert h using 1
  funext x
  induction x with
  | nil => rfl
  | cons b x ih =>
    change delimit [b] ++ bitEncode x = _
    rw [ih, scan]

private theorem polySize : IsPolyTime (fun x : Word => unary x.length) := by
  have h := polyScan (fun (_ : Unit) _ => ((), [true])) (fun _ => []) ()
  convert h using 1
  funext x
  induction x with
  | nil => rfl
  | cons b x ih => simp [scan, ← ih, unary, List.replicate_succ]

private theorem WordMap.atIndex {f : A → Word} (h : WordMap e f) (i : NumP e n) :
    WordMap e (fun x => frameAt (encodeNat (n x)) (f x)) := by
  obtain ⟨_, hu, u⟩ := h
  obtain ⟨_, hv, v⟩ := i.bin
  exact ⟨_, polyFrameAt hv hu, fun x => by rw [u, v]⟩

private theorem WordMap.natEq {f : A → Word} (h : WordMap e f) (i : NumP e n) :
    WordMap e (fun x => decide (decodeNat (f x) = n x)) := by
  obtain ⟨_, hu, u⟩ := h
  obtain ⟨_, hv, v⟩ := i.bin
  exact ⟨_, polyNatEq hu hv, fun x => by rw [u, v, decode_encodeNat]⟩

private theorem WordMap.combine {f g : A → Bool} (h : WordMap e f) (k : WordMap e g)
    (op : Bool → Bool → Bool) : WordMap e (fun x => op (f x) (g x)) := by
  obtain ⟨_, hu, u⟩ := h
  obtain ⟨_, hv, v⟩ := k
  exact ⟨_, IsPolyTime.combine op hu hv, fun x => by rw [u, v]⟩

private def urgent (a : ℕ) (bits : Word) (i j : ℕ) :=
  let p := frameAt (encodeNat (j - 1)) (bitEncode (pairs a))
  let edge := (frameAt (encodeNat (j - 1)) (bitEncode bits)).headD false
  !edge && (decide (decodeNat (firstFrame p) = i) || decide (decodeNat (afterFrame p) = i))


private theorem polyUrgent {i j : A → ℕ} {b : A → Word} (ha : NumP e n)
    (hb : WordMap e b) (hi : NumP e i) (hj : NumP e j) :
    WordMap e (fun x => urgent (n x) (b x) (i x) (j x)) := by
  have t := hj.sub (numConst e 1)
  have p := ha.pairsCode.atIndex t
  have same := ((p.map polyFirstFrame).natEq hi).combine
    ((p.map polyAfterFrame).natEq hi) (· || ·)
  have edge := ((hb.map polyBits).atIndex t).map (polyHead polySelf)
  exact edge.combine same (fun z w => !z && w)


private theorem bitAt {α : Type} [BitstringEncoding α] (xs : List α) (r : ℕ) :
    frameAt (encodeNat r) (bitEncode xs) = (xs.map bitEncode).getD r [] := by
  change frameAt _ (((xs.map bitEncode).map delimit).flatten) = _
  simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]

private theorem urgent_at {a : ℕ} {b : Word} (h : b.length = (pairs a).length)
    (i r : ℕ) (hr : r < b.length) :
    urgent a b i (r + 1) = true ↔ b[r] = false ∧
      ((pairs a)[r]'(by omega) |>.1) = i ∨
      b[r] = false ∧ ((pairs a)[r]'(by omega) |>.2) = i := by
  have hp : r < (pairs a).length := by omega
  simp only [urgent, Nat.add_sub_cancel, bitAt, List.getD, List.getElem?_map,
    List.getElem?_eq_getElem hr, List.getElem?_eq_getElem hp, Option.map_some, Option.getD_some]
  generalize (pairs a)[r] = p
  change ((!([b[r]] : Word).headD false && (decide
    (decodeNat (firstFrame (delimit (encodeNat p.1) ++ encodeNat p.2)) = i) ||
    decide (decodeNat (afterFrame (delimit (encodeNat p.1) ++ encodeNat p.2)) = i))) = true) ↔ _
  simp [decode_encodeNat, and_or_left]

private theorem ite_t {α : Type} {c : Prop} [Decidable c] (h : c) {x y : α} :
    (if c then x else y) = x := by
  simp [h]

private theorem ite_f {α : Type} {c : Prop} [Decidable c] (h : ¬c) {x y : α} :
    (if c then x else y) = y := by
  simp [h]

section Pairs

variable {a : ℕ} {b : List Bool}

private theorem adj_false_of_pair (h : b.length = (pairs a).length) {r : ℕ}
    (hr : r < b.length) (hb : b[r] = false) :
    adjBits a b ((pairs a)[r]'(by omega)).1 ((pairs a)[r]'(by omega)).2 = false := by
  have hp : r < (pairs a).length := by omega
  have hm : ((pairs a)[r].1, (pairs a)[r].2) ∈ pairs a := List.getElem_mem hp
  have hm' := mem_pairs.mp hm
  have hidx : (pairs a).idxOf (pairs a)[r] = r := (pairs_nodup a).idxOf_getElem r hp
  rw [adjBits_eq_getElem h hm'.1 hm'.2]
  simp only [Prod.mk.eta, hidx, hb]

private theorem pair_of_nonadj (h : b.length = (pairs a).length) {i i' : ℕ} (hii : i < i')
    (hi' : i' < a) (hadj : adjBits a b i i' = false) :
    ∃ r, ∃ hr : r < b.length, b[r] = false ∧ ((pairs a)[r]'(by omega)) = (i, i') := by
  have hm : (i, i') ∈ pairs a := mem_pairs.mpr ⟨hii, hi'⟩
  have hl := List.idxOf_lt_length_of_mem hm
  refine ⟨(pairs a).idxOf (i, i'), by omega, ?_, List.getElem_idxOf hl⟩
  rw [adjBits_eq_getElem h hii hi'] at hadj
  exact hadj

end Pairs

private theorem polyFalses : IsPolyTime (fun x : Word => unary (x.count false)) := by
  have h := polyScan (fun (_ : Unit) b => ((), if b then [] else [true])) (fun _ => []) ()
  convert h using 1
  funext x
  induction x with
  | nil => rfl
  | cons c x ih => cases c <;> simp [scan, ← ih, unary, List.replicate_succ]

private theorem split_false (x : Word) (h : 1 ≤ x.count false) :
    ∃ k r, x = unary k ++ false :: r ∧ r.count false + 1 = x.count false := by
  induction x with
  | nil => simp at h
  | cons c x ih =>
    cases c with
    | false => exact ⟨0, x, by simp [unary], by simp⟩
    | true =>
      obtain ⟨k, r, rfl, hr⟩ := ih (by simpa using h)
      exact ⟨k + 1, r, by simp [unary, List.replicate_succ], by simpa using hr⟩

private theorem parse (x : Word) (h : 1 < x.count false) :
    ∃ k n bits, x = unary k ++ false :: (unary n ++ false :: bits) := by
  obtain ⟨k, r, rfl, hr⟩ := split_false x (by omega)
  obtain ⟨n, bits, rfl, _⟩ := split_false r (by omega)
  exact ⟨k, n, bits, rfl⟩

private def kPart (x : Word) := readPart true x

private def nPart (x : Word) := readPart true (readPart false x)

private def bPart (x : Word) := readPart false (readPart false x)

private def valid (x : Word) : Bool :=
  decide (1 < x.count false) &&
    !decide (2 * (bPart x).length < (nPart x).length * ((nPart x).length - 1)) &&
    !decide ((nPart x).length * ((nPart x).length - 1) < 2 * (bPart x).length)

private theorem count_enc (k n : ℕ) (bits : Word) :
    (encodeKG k n bits).count false = bits.count false + 2 := by
  simp [encodeKG, List.count_append, List.count_replicate]

private theorem len_unary (n : ℕ) : (unary n).length = n := by
  simp [unary]

private theorem kPart_enc (k n : ℕ) (bits : Word) : kPart (encodeKG k n bits) = unary k := by
  change readPart true (unary k ++ false :: (unary n ++ false :: bits)) = _
  rw [readPart_eq, ite_t rfl]

private theorem nPart_enc (k n : ℕ) (bits : Word) : nPart (encodeKG k n bits) = unary n := by
  change readPart true (readPart false (unary k ++ false :: (unary n ++ false :: bits))) = _
  rw [readPart_eq, ite_f Bool.false_ne_true, readPart_eq, ite_t rfl]

private theorem bPart_enc (k n : ℕ) (bits : Word) : bPart (encodeKG k n bits) = bits := by
  change readPart false (readPart false (unary k ++ false :: (unary n ++ false :: bits))) = _
  rw [readPart_eq, ite_f Bool.false_ne_true, readPart_eq, ite_f Bool.false_ne_true]

private theorem valid_enc {k n : ℕ} {bits : Word} (hl : bits.length = (pairs n).length) :
    valid (encodeKG k n bits) = true := by
  have h2 := two_mul_length_pairs n
  simp only [valid, count_enc, nPart_enc, bPart_enc, len_unary, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  omega


/-- The conflicts of a graph, indexed by pair positions: index `0` marks every vertex, and index
`r + 1` marks both endpoints of pair `r` when that pair is not an edge. -/
private def conf (n : ℕ) (bits : Word) (j : Fin (bits.length + 1)) (v : Fin n) : Bool :=
  decide (j.val < 1) || urgent n bits v.val j.val

private theorem conf_zero (n : ℕ) (bits : Word) (v : Fin n) : conf n bits 0 v = true := by
  simp [conf]

private theorem conf_succ {n : ℕ} {bits : Word} (h : bits.length = (pairs n).length) (r : ℕ)
    (hr : r < bits.length) (v : Fin n) :
    conf n bits ⟨r + 1, by omega⟩ v = true ↔ bits[r] = false ∧
      (((pairs n)[r]'(by omega)).1 = v ∨ ((pairs n)[r]'(by omega)).2 = v) := by
  have h0 : decide (r + 1 < 1) = false := by simp
  simp only [conf, h0, Bool.false_or, urgent_at h v.val r hr, and_or_left]

private theorem conf_iff_clique {n : ℕ} {bits : Word} (h : bits.length = (pairs n).length)
    (k : ℕ) (S : Finset (Fin n)) :
    (S.card = k ∧ ∀ j : Fin (bits.length + 1), j ≠ 0 →
      (S.filter fun v => conf n bits j v).card ≤ 1) ↔ (toGraph n bits).IsNClique k S := by
  constructor
  · rintro ⟨hS, hfree⟩
    refine ⟨?_, hS⟩
    intro u hu w hw hne
    by_contra hadj
    have hf : adjBits n bits u w = false := by
      by_contra hc
      exact hadj ⟨hne, by simpa using hc⟩
    obtain ⟨r, hr, hcu, hcw⟩ : ∃ r, ∃ hr : r < bits.length,
        conf n bits ⟨r + 1, by omega⟩ u = true ∧ conf n bits ⟨r + 1, by omega⟩ w = true := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with lt | gt
      · obtain ⟨r, hr, hb, hp⟩ := pair_of_nonadj h lt w.isLt hf
        exact ⟨r, hr, (conf_succ h r hr u).mpr ⟨hb, by simp [hp]⟩,
          (conf_succ h r hr w).mpr ⟨hb, by simp [hp]⟩⟩
      · rw [adjBits_comm] at hf
        obtain ⟨r, hr, hb, hp⟩ := pair_of_nonadj h gt u.isLt hf
        exact ⟨r, hr, (conf_succ h r hr u).mpr ⟨hb, by simp [hp]⟩,
          (conf_succ h r hr w).mpr ⟨hb, by simp [hp]⟩⟩
    have hj : (⟨r + 1, by omega⟩ : Fin (bits.length + 1)) ≠ 0 := by
      intro he
      have := congrArg Fin.val he
      simp at this
    exact hne (Finset.card_le_one.mp (hfree _ hj) _ (Finset.mem_filter.mpr ⟨hu, hcu⟩) _
      (Finset.mem_filter.mpr ⟨hw, hcw⟩))
  · intro hcl
    refine ⟨hcl.card_eq, fun j hj => ?_⟩
    have hj0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
    obtain ⟨r, hr, rfl⟩ : ∃ r, ∃ hr : r < bits.length, j = ⟨r + 1, by omega⟩ :=
      ⟨j.val - 1, by have := j.isLt; omega, Fin.ext (by simp only; omega)⟩
    apply Finset.card_le_one.mpr
    intro v hv v' hv'
    obtain ⟨hvS, hvC⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv'S, hv'C⟩ := Finset.mem_filter.mp hv'
    by_contra hne
    obtain ⟨hb, e1⟩ := (conf_succ h r hr v).mp hvC
    obtain ⟨-, e2⟩ := (conf_succ h r hr v').mp hv'C
    have hf := adj_false_of_pair h hr hb
    have hadj := (hcl.isClique hvS hv'S hne).2
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
    · exact hne (Fin.ext (e1.symm.trans e2))
    · rw [← e1, ← e2, hf] at hadj
      exact Bool.false_ne_true hadj
    · rw [← e1, ← e2, adjBits_comm, hf] at hadj
      exact Bool.false_ne_true hadj
    · exact hne (Fin.ext (e1.symm.trans e2))

private def graphInstance (n k : ℕ) (bits : Word) :
    MultiprocessorTaskOpenShopChainsTardinessInstance :=
  chainInstance (conf n bits) k

private theorem graphInstance_dec {n k : ℕ} {bits : Word} (h : bits.length = (pairs n).length)
    (hn : 0 < n) (hk : k ≤ n) :
    multiprocessorTaskOpenShopChainsLateJobsDec (bitEncode (graphInstance n k bits)) = true ↔
      ∃ S, (toGraph n bits).IsNClique k S := by
  have hw := chainInstance_wellFormed (conf n bits) k hn
  have hf := chainInstance_feasible (conf n bits) k hk (conf_zero n bits)
  change multiprocessorTaskOpenShopChainsLateJobsDec
    (bitEncode (chainInstance (conf n bits) k)) = true ↔ _
  simp only [multiprocessorTaskOpenShopChainsLateJobsDec, bitDecode_bitEncode,
    decide_eq_true_eq, hw, true_and, hf, conf_iff_clique h]

private def cf (n : ℕ) (bits : Word) (v j : ℕ) : Bool :=
  decide (j < 1) || urgent n bits v j

private def dl (k j : ℕ) : ℕ :=
  if decide (j < 1) then 2 * k else k * (2 * j + 1) + 1

private def due (k n : ℕ) (bits : Word) (v j b : ℕ) : ℕ :=
  if (decide (0 < b) == cf n bits v j) then dl k j else 0

private def jobsOf (k n : ℕ) (bits : Word) : List (List ℕ × ℕ) :=
  (List.range n).flatMap fun v => (List.range (bits.length + 1)).flatMap fun j =>
    (List.range 2).map fun b => ([1], due k n bits v j b)

private def arcsOf (n L : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun v => (List.range L).flatMap fun i =>
    if decide (i + 1 < L) then [(v * L + i, v * L + i + 1)] else []

/-- The instance written out with explicit loops, in the form the emitter produces. -/
private def build (k n : ℕ) (bits : Word) : MultiprocessorTaskOpenShopChainsTardinessInstance :=
  (2, [[0]], jobsOf k n bits, arcsOf n (2 * (bits.length + 1)),
    n * (2 * (bits.length + 1)) - k * (bits.length + 1))

private theorem flatMap_range_mul {α : Type} (n L : ℕ) (F : ℕ → List α) :
    (List.range (n * L)).flatMap F =
      (List.range n).flatMap fun v => (List.range L).flatMap fun i => F (v * L + i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ,
      List.flatMap_append]
    simp [List.flatMap_map]

private theorem filter_map_flatMap {α β : Type} (l : List α) (p : α → Bool) (g : α → β) :
    (l.filter p).map g = l.flatMap fun a => if p a then [g a] else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.flatMap_cons]
    split <;> simp [*]

private theorem divmod {v i L : ℕ} (hi : i < L) : (v * L + i) / L = v ∧ (v * L + i) % L = i := by
  have hL : 0 < L := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hi, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hi]
  exact ⟨Nat.zero_add v, rfl⟩

private theorem arcs_eq (n L : ℕ) : chainArcs n L = arcsOf n L := by
  unfold chainArcs arcsOf
  rw [filter_map_flatMap, flatMap_range_mul]
  refine List.flatMap_congr fun v hv => List.flatMap_congr fun i hi => ?_
  have hv' := List.mem_range.mp hv
  have hi' := List.mem_range.mp hi
  obtain ⟨-, hmod⟩ := divmod (v := v) hi'
  have hle := Nat.mul_le_mul_right L (show v + 1 ≤ n by omega)
  rw [Nat.succ_mul] at hle
  by_cases h : i + 1 < L
  · have h1 : v * L + i + 1 < n * L := by omega
    simp [hmod, h, h1]
  · simp [hmod, h]

private theorem markerDue_eq (n k : ℕ) (bits : Word) (v : Fin n)
    (i : Fin (2 * (bits.length + 1))) :
    markerDue (conf n bits) k v i = due k n bits v.val (i.val / 2) (i.val % 2) := by
  have hc : conf n bits (chainPhase i) v = cf n bits v.val (i.val / 2) := rfl
  have hp : (chainPhase i).val = i.val / 2 := rfl
  have hm : (i = marker (conf n bits) (chainPhase i) v) ↔
      (decide (0 < i.val % 2) == cf n bits v.val (i.val / 2)) = true := by
    rw [Fin.ext_iff, marker_val, hc, hp]
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;>
      cases cf n bits v.val (i.val / 2) <;> simp [h] <;> omega
  have hd : deadline k (chainPhase i) = dl k (i.val / 2) := by
    unfold deadline dl
    by_cases hj : i.val / 2 = 0
    · have : chainPhase i = 0 := Fin.ext hj
      simp [this, hj]
    · have : chainPhase i ≠ 0 := fun h => hj (by rw [← hp, h]; rfl)
      simp [this, hj, hp]
  change (if i = marker (conf n bits) (chainPhase i) v then deadline k (chainPhase i) else 0) = _
  unfold due
  by_cases h : i = marker (conf n bits) (chainPhase i) v
  · rw [ite_t h, ite_t (hm.mp h), hd]
  · rw [ite_f h, ite_f (fun h' => h (hm.mpr h'))]

private theorem jobs_eq (n k : ℕ) (bits : Word) :
    (graphInstance n k bits).2.2.1 = jobsOf k n bits := by
  have h1 : (graphInstance n k bits).2.2.1 = (List.range (n * (2 * (bits.length + 1)))).map
      (fun a => (([1] : List ℕ), due k n bits (a / (2 * (bits.length + 1)))
        (a % (2 * (bits.length + 1)) / 2) (a % (2 * (bits.length + 1)) % 2))) := by
    apply List.ext_getElem (by simp [graphInstance, chainInstance])
    intro a ha hb
    simp only [graphInstance, chainInstance, List.getElem_ofFn, List.getElem_map,
      List.getElem_range, finProdFinEquiv_symm_apply, markerDue_eq]
    rfl
  rw [h1, List.map_eq_flatMap, flatMap_range_mul,
    show 2 * (bits.length + 1) = (bits.length + 1) * 2 from Nat.mul_comm _ _]
  unfold jobsOf
  refine List.flatMap_congr fun v hv => ?_
  rw [flatMap_range_mul]
  refine List.flatMap_congr fun j hj => ?_
  rw [List.map_eq_flatMap]
  refine List.flatMap_congr fun b hb => ?_
  have hb' := List.mem_range.mp hb
  have hj' := List.mem_range.mp hj
  obtain ⟨e1, e2⟩ := divmod (v := v) (show j * 2 + b < (bits.length + 1) * 2 by omega)
  simp only [e1, e2, List.singleton_inj, Prod.mk.injEq, true_and]
  congr 1 <;> omega

private theorem build_eq (n k : ℕ) (bits : Word) : graphInstance n k bits = build k n bits := by
  unfold build
  rw [← jobs_eq, ← arcs_eq]
  rfl

private def reject : Word := [true]

private theorem reject_dec : multiprocessorTaskOpenShopChainsLateJobsDec reject = false := by
  have h : bitDecode (α := MultiprocessorTaskOpenShopChainsTardinessInstance) reject = none := rfl
  simp [multiprocessorTaskOpenShopChainsLateJobsDec, h]

private def accept : Word := bitEncode (build 0 1 [])

private theorem accept_dec : multiprocessorTaskOpenShopChainsLateJobsDec accept = true := by
  rw [accept, ← build_eq]
  exact (graphInstance_dec (n := 1) (k := 0) (bits := []) (by decide) Nat.one_pos
    (Nat.zero_le _)).mpr ⟨∅, by simp⟩

private def reduce (x : Word) : Word :=
  if valid x then
    (if decide ((nPart x).length < (kPart x).length) then reject
    else if decide ((nPart x).length < 1) then accept
    else bitEncode (build (kPart x).length (nPart x).length (bPart x)))
  else reject

private theorem reduce_correct (x : Word) :
    cliqueDec x = multiprocessorTaskOpenShopChainsLateJobsDec (reduce x) := by
  rw [Bool.eq_iff_iff, reduce]
  split
  · next hv =>
    have hc : 1 < x.count false := by
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1
    obtain ⟨k, n, bits, hx⟩ := parse x hc
    have hx' : x = encodeKG k n bits := hx
    subst hx'
    simp only [valid, nPart_enc, bPart_enc, len_unary, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at hv
    have hl : bits.length = (pairs n).length := by
      have := two_mul_length_pairs n
      omega
    rw [kPart_enc, nPart_enc, bPart_enc, len_unary, len_unary, cliqueDec,
      kgDec_encodeKG_eq_true]
    simp only [hl, true_and]
    by_cases hnk : n < k
    · rw [ite_t (by simpa using hnk), reject_dec]
      simp only [Bool.false_eq_true, iff_false]
      rintro ⟨S, hS⟩
      have hc : S.card ≤ n := by simpa using Finset.card_le_univ S
      have := hS.card_eq
      omega
    · rw [ite_f (by simpa using hnk)]
      by_cases hn : n < 1
      · rw [ite_t (by simpa using hn), accept_dec]
        have hk : k = 0 := by omega
        exact ⟨fun _ => rfl, fun _ => ⟨∅, by simp [hk]⟩⟩
      · rw [ite_f (by simpa using hn), ← build_eq]
        exact (graphInstance_dec hl (by omega) (by omega)).symm
  · next hv =>
    rw [reject_dec]
    refine ⟨fun hh => ?_, fun hh => absurd hh Bool.false_ne_true⟩
    exfalso
    simp only [cliqueDec, kgDec, decide_eq_true_eq] at hh
    obtain ⟨k, n, bits, rfl, hl, -⟩ := hh
    exact hv (valid_enc hl)

private theorem polyBuild {k n : A → ℕ} {b : A → List Bool} (hk : NumP e k) (hn : NumP e n)
    (hb : WordMap e b) : WordMap e (fun x => bitEncode (build (k x) (n x) (b x))) := by
  have size : NumP e (fun x => (b x).length) := hb.map polySize
  have m1 := size.add (numConst _ 1)
  have L := (numConst _ 2).mul m1
  have v := (indexP e).up.up
  have j := (indexP (ext e)).up
  have bb := indexP (ext (ext e))
  have kk := hk.up.up.up
  have one := numConst (ext (ext (ext e))) 1
  have cfW := (j.lt one).combine (polyUrgent hn.up.up.up hb.up.up.up v j) (· || ·)
  have dlN : NumP (ext (ext (ext e))) (fun x => dl (k x.1.1.1) x.1.2) := by
    simpa only [NumP, dl, apply_ite unary] using
      (j.lt one).cond ((numConst _ 2).mul kk) ((kk.mul (((numConst _ 2).mul j).add one)).add one)
  have test := ((numConst _ 0).lt bb).combine cfW (· == ·)
  have dueN : NumP (ext (ext (ext e)))
      (fun x => due (k x.1.1.1) (n x.1.1.1) (b x.1.1.1) x.1.1.2 x.1.2 x.2) := by
    obtain ⟨g, hg, he⟩ := test.cond dlN (numConst _ 0)
    exact ⟨g, hg, fun x => (he x).trans (apply_ite unary _ _ _).symm⟩
  have jobW := ((constP (ext (ext (ext e))) (delimit (bitEncode ([1] : List ℕ)))).app
    dueN.bin).frame
  have jobs : WordMap e (fun x => bitEncode (build (k x) (n x) (b x)).2.2.1) := by
    simp only [build, jobsOf, codeFlat, codeMap]
    exact hn.loop (m1.up.loop ((numConst _ 2).up.up.loop jobW))
  have base := ((indexP e).mul L.up).up
  have i := indexP (ext e)
  have one' := numConst (ext (ext e)) 1
  have out := ((base.add i).bin.frame.app ((base.add i).add one').bin).frame
  have hh (a c : ℕ) (p : ℕ × ℕ) :
      bitEncode (if decide (a < c) then [p] else []) =
        if decide (a < c) then delimit (bitEncode p) else [] := by
    split
    · exact List.append_nil _
    · rfl
  have arcs : WordMap e (fun x => bitEncode (build (k x) (n x) (b x)).2.2.2.1) := by
    simp only [build, arcsOf, codeFlat, hh]
    exact hn.loop (L.up.loop (((i.add one').lt L.up.up).cond out (constP _ [])))
  have bound := (hn.mul L).sub (hk.mul m1)
  exact (constP e (delimit (bitEncode (2 : ℕ)))).app
    ((constP e (delimit (bitEncode ([[0]] : List (List ℕ))))).app
      (jobs.frame.app (arcs.frame.app bound.bin)))

private theorem polyReduce : IsPolyTime reduce := by
  have kW : WordMap (id : Word → Word) kPart := ⟨_, polyPart true, fun _ => rfl⟩
  have nW : WordMap (id : Word → Word) nPart :=
    ⟨_, (polyPart false).comp (polyPart true), fun _ => rfl⟩
  have bW : WordMap (id : Word → Word) bPart :=
    ⟨_, (polyPart false).comp (polyPart false), fun _ => rfl⟩
  have kP : NumP id (fun x => (kPart x).length) := kW.map polySize
  have nP : NumP id (fun x => (nPart x).length) := nW.map polySize
  have bP : NumP id (fun x => (bPart x).length) := bW.map polySize
  have cP : NumP id (fun x : Word => x.count false) := ⟨_, polyFalses, fun _ => rfl⟩
  have lhs := (numConst id 2).mul bP
  have rhs := nP.mul (nP.sub (numConst id 1))
  have vW : WordMap id valid :=
    (((numConst id 1).lt cP).combine (lhs.lt rhs) (fun z w => z && !w)).combine
      (rhs.lt lhs) (fun z w => z && !w)
  have iW := (nP.lt kP).cond (constP _ reject) ((nP.lt (numConst _ 1)).cond (constP _ accept)
    (polyBuild kP nP bW))
  obtain ⟨g, hg, he⟩ := vW.cond iW (constP id reject)
  have : g = reduce := funext fun x => he x
  exact this ▸ hg

end Emit

end Helpers

/-- **SAT reduces to `OMPT2|chains; p_ij = 1|ΣU_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003); Brucker and Knust, *Complexity results
for scheduling problems*; Brucker (2007), Chapter 11. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskOpenShopChainsLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopChainsLateJobsDec
    := by
  obtain ⟨f, hf, hfx⟩ := Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec
  exact ⟨reduce ∘ f, hf.comp polyReduce, fun x => (hfx x).trans (reduce_correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsLateJobs
