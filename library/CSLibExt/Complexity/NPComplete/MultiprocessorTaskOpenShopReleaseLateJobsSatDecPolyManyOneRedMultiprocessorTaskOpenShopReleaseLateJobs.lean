/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobsDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to multiprocessor-task open shop with release dates and late jobs

The reduction goes through 3-colorability. Each vertex has three stages, one for each color.
Stages share a machine when they belong to the same vertex or correspond to equal colors
at adjacent vertices. There is one job per vertex, with release date zero and a deadline
equal to the number of stages. No late jobs are allowed. A feasible schedule uses every job
at time zero, and the stages run at that time select a color for each vertex. A proper coloring
gives a schedule by rotating the jobs over the stages.

S. A. Kravchenko (2000), *On the complexity of minimizing the number of late jobs
in unit time open shop*, Discrete Applied Mathematics 100, 127–132. P. Brucker and S. Knust,
*Complexity results for scheduling problems*. P. Brucker, *Scheduling Algorithms*, 4th ed.,
Springer (2004), Chapter 11.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (UnitJobs)
open MultiprocessorTaskOpenShopPrecedenceMakespan (IsMPTOpenShopSchedule)
open Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private def machine (i tag : ℕ) : ℕ := 2 ^ (8 * i + tag)

private theorem machine_eq {i j a b : ℕ} (ha : a < 8) (hb : b < 8) :
    machine i a = machine j b ↔ i = j ∧ a = b := by
  rw [machine, machine, Nat.pow_right_inj (by decide : 1 < 2)]
  omega

-- Tags distinguish the vertex's shared machine, its three stage markers, and the
-- three machines for an edge occurrence. The occurrence is indexed by the suffix length.
private def edgeMachines (v : ℕ) (a : Fin 3) : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (u, w) :: es =>
    (if v = u ∨ v = w then [machine (edgeBits es).length (4 + a.val)] else []) ++
      edgeMachines v a es

private def stage (es : List (ℕ × ℕ)) (v : ℕ) (a : Fin 3) : List ℕ :=
  machine v 0 :: machine v (1 + a.val) :: edgeMachines v a es

private theorem edgeBits_pair_size (x y : ℕ) (es : List (ℕ × ℕ)) :
    (edgeBits ((x, y) :: es)).length = (edgeBits es).length + x + y + 2 := by
  simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

private theorem edgeMachines_mem {v m : ℕ} {a : Fin 3} {es : List (ℕ × ℕ)}
    (h : m ∈ edgeMachines v a es) :
    ∃ i < (edgeBits es).length, m = machine i (4 + a.val) := by
  induction es with
  | nil => simp [edgeMachines] at h
  | cons e es ih =>
    obtain ⟨u, w⟩ := e
    have htail : (edgeBits es).length < (edgeBits ((u, w) :: es)).length := by
      rw [edgeBits_pair_size]
      omega
    rw [edgeMachines, List.mem_append] at h
    rcases h with h | h
    · split at h
      · exact ⟨_, htail, List.mem_singleton.mp h⟩
      · simp at h
    · obtain ⟨i, hi, rfl⟩ := ih h
      exact ⟨i, hi.trans htail, rfl⟩

private theorem edgeMachines_share {u v : ℕ} {a b : Fin 3} {es : List (ℕ × ℕ)}
    (hne : u ≠ v) :
    (∃ m, m ∈ edgeMachines u a es ∧ m ∈ edgeMachines v b es) ↔
      a = b ∧ ((u, v) ∈ es ∨ (v, u) ∈ es) := by
  induction es with
  | nil => simp [edgeMachines]
  | cons e es ih =>
    obtain ⟨x, y⟩ := e
    have ha : 4 + a.val < 8 := by have := a.isLt; omega
    have hb : 4 + b.val < 8 := by have := b.isLt; omega
    have mem (w : ℕ) (c : Fin 3) (m : ℕ) :
        m ∈ edgeMachines w c ((x, y) :: es) ↔
          ((w = x ∨ w = y) ∧ m = machine (edgeBits es).length (4 + c.val)) ∨
            m ∈ edgeMachines w c es := by
      by_cases hw : w = x ∨ w = y <;> simp [edgeMachines, hw]
    simp only [mem]
    constructor
    · rintro ⟨m, hm, hn⟩
      rcases hm with ⟨hu, rfl⟩ | hu <;> rcases hn with ⟨hv, he⟩ | hv
      · have hc := (machine_eq ha hb).mp he
        refine ⟨Fin.ext (by omega), ?_⟩
        simp only [List.mem_cons, Prod.mk.injEq]
        grind
      · obtain ⟨i, hi, he⟩ := edgeMachines_mem hv
        have := (machine_eq ha hb).mp he
        omega
      · obtain ⟨i, hi, he'⟩ := edgeMachines_mem hu
        have := (machine_eq ha hb).mp (he'.symm.trans he)
        omega
      · obtain ⟨he, hh | hh⟩ := ih.mp ⟨m, hu, hv⟩
        · exact ⟨he, Or.inl (List.mem_cons_of_mem _ hh)⟩
        · exact ⟨he, Or.inr (List.mem_cons_of_mem _ hh)⟩
    · rintro ⟨rfl, h | h⟩
      · rcases List.mem_cons.mp h with h | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨_, Or.inl ⟨Or.inl rfl, rfl⟩, Or.inl ⟨Or.inr rfl, rfl⟩⟩
        · obtain ⟨m, hm, hn⟩ := ih.mpr ⟨rfl, Or.inl h⟩
          exact ⟨m, Or.inr hm, Or.inr hn⟩
      · rcases List.mem_cons.mp h with h | h
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact ⟨_, Or.inl ⟨Or.inr rfl, rfl⟩, Or.inl ⟨Or.inl rfl, rfl⟩⟩
        · obtain ⟨m, hm, hn⟩ := ih.mpr ⟨rfl, Or.inr h⟩
          exact ⟨m, Or.inr hm, Or.inr hn⟩

private theorem stage_share {u v : ℕ} {a b : Fin 3} {es : List (ℕ × ℕ)} :
    (∃ m, m ∈ stage es u a ∧ m ∈ stage es v b) ↔
      u = v ∨ a = b ∧ ((u, v) ∈ es ∨ (v, u) ∈ es) := by
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : u = v
  · exact iff_of_true ⟨machine u 0, by simp [stage], by simp [stage, h]⟩ (Or.inl h)
  rw [or_iff_right h, ← edgeMachines_share h]
  constructor
  · rintro ⟨m, hm, hn⟩
    simp only [stage, List.mem_cons] at hm hn
    rcases hm with rfl | rfl | hm <;> rcases hn with he | he | hn
    all_goals first
      | exact ⟨m, hm, hn⟩
      | have := (machine_eq (by omega) (by omega)).mp he; omega
      | obtain ⟨i, -, hi⟩ := edgeMachines_mem hn
        have := (machine_eq (by omega) (by omega)).mp hi; omega
      | obtain ⟨i, -, hi⟩ := edgeMachines_mem hm
        have := (machine_eq (by omega) (by omega)).mp (hi.symm.trans he); omega
  · rintro ⟨m, hm, hn⟩
    exact ⟨m, by simp [stage, hm], by simp [stage, hn]⟩

private def stages (es : List (ℕ × ℕ)) : ℕ → List (List ℕ)
  | 0 => []
  | n + 1 => stage es n 0 :: stage es n 1 :: stage es n 2 :: stages es n

@[simp] private theorem stages_length (es : List (ℕ × ℕ)) (n : ℕ) :
    (stages es n).length = n * 3 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [stages, List.length_cons, ih]
    omega

private theorem stages_getElem (es : List (ℕ × ℕ)) (n k : ℕ) (hk : k < (stages es n).length) :
    (stages es n)[k] = stage es (n - 1 - k / 3) ⟨k % 3, by omega⟩ := by
  induction n generalizing k with
  | zero => simp [stages] at hk
  | succ n ih =>
    rcases k with _ | _ | _ | k
    · simp [stages]
    · simp [stages]
    · simp [stages]
    · have h' : k < (stages es n).length := by
        rw [stages_length] at hk ⊢
        omega
      change (stages es n)[k]'h' = _
      rw [ih k h']
      congr 1
      · omega
      · apply Fin.ext
        dsimp only
        omega

private def unitJob (n : ℕ) : List ℕ × (ℕ × ℕ) :=
  (List.replicate (n * 3) 1, (0, n * 3))

private def shop (n : ℕ) (es : List (ℕ × ℕ)) : MultiprocessorTaskOpenShopReleaseLateJobsInstance :=
  (machine (n + (edgeBits es).length + 1) 0, stages es n,
    List.replicate n (unitJob n), 0)

-- The cast indexes the list of stages. Reversing the vertex index accounts for
-- the countdown order in which the machine sets are emitted.
private def stageIndex (es : List (ℕ × ℕ)) (n : ℕ) :
    Fin n × Fin 3 ≃ Fin (stages es n).length :=
  (Equiv.prodCongr (Fin.revPerm : Equiv.Perm (Fin n)) (Equiv.refl _)).trans
    (finProdFinEquiv.trans (finCongr (stages_length es n).symm))

private theorem stageIndex_get (es : List (ℕ × ℕ)) (n : ℕ) (v : Fin n) (a : Fin 3) :
    (stages es n).get (stageIndex es n (v, a)) = stage es v.val a := by
  have index : (stageIndex es n (v, a)).val = a.val + 3 * v.rev.val := rfl
  rw [List.get_eq_getElem, stages_getElem]
  simp only [index, Fin.val_rev]
  congr 1
  · have := v.isLt
    have := a.isLt
    omega
  · apply Fin.ext
    have := a.isLt
    dsimp
    omega

private theorem stage_marker {es : List (ℕ × ℕ)} {v w : ℕ} {a b : Fin 3}
    (h : machine v (1 + a.val) ∈ stage es w b) : v = w ∧ a = b := by
  have ha := a.isLt
  have hb := b.isLt
  rw [stage, List.mem_cons, List.mem_cons] at h
  rcases h with h | h | h
  · have := (machine_eq (by omega) (by omega)).mp h
    omega
  · obtain ⟨h₁, h₂⟩ := (machine_eq (by omega) (by omega)).mp h
    exact ⟨h₁, Fin.ext (by omega)⟩
  · obtain ⟨i, -, hi⟩ := edgeMachines_mem h
    have := (machine_eq (by omega) (by omega)).mp hi
    omega

private theorem shop_wellFormed {n : ℕ} (hn : 0 < n) (es : List (ℕ × ℕ)) :
    WellFormed (shop n es) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro h
    have ht := congrArg List.length h
    change (stages es n).length = 0 at ht
    rw [stages_length] at ht
    omega
  · intro M hM m hm
    change M ∈ stages es n at hM
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hM
    obtain ⟨⟨v, a⟩, h⟩ := (stageIndex es n).surjective ⟨k, hk⟩
    change m ∈ (stages es n).get ⟨k, hk⟩ at hm
    rw [← h, stageIndex_get, stage, List.mem_cons, List.mem_cons] at hm
    have hv := v.isLt
    have ha := a.isLt
    rcases hm with rfl | rfl | hm
    · exact Nat.pow_lt_pow_right (by decide) (by omega)
    · exact Nat.pow_lt_pow_right (by decide) (by omega)
    · obtain ⟨i, hi, rfl⟩ := edgeMachines_mem hm
      exact Nat.pow_lt_pow_right (by decide) (by omega)
  · change ((stages es n).map List.toFinset).Nodup
    rw [List.nodup_iff_injective_get]
    intro i j h
    let i' : Fin (stages es n).length := i.cast (by simp)
    let j' : Fin (stages es n).length := j.cast (by simp)
    have h' : ((stages es n).get i').toFinset = ((stages es n).get j').toFinset := by
      simpa only [List.get_eq_getElem, List.getElem_map, i', j', Fin.val_cast] using h
    obtain ⟨⟨v, a⟩, hi⟩ := (stageIndex es n).surjective i'
    obtain ⟨⟨w, b⟩, hj⟩ := (stageIndex es n).surjective j'
    have hs : (stage es v a).toFinset = (stage es w b).toFinset := by
      rwa [← hi, ← hj, stageIndex_get, stageIndex_get] at h'
    have hm : machine v (1 + a.val) ∈ (stage es v a).toFinset := by simp [stage]
    rw [hs, List.mem_toFinset] at hm
    obtain ⟨hv, ha⟩ := stage_marker hm
    have hp : (v, a) = (w, b) := Prod.ext (Fin.ext hv) ha
    apply Fin.ext
    have he : i' = j' := hi.symm.trans ((congrArg (stageIndex es n) hp).trans hj)
    change i'.val = j'.val
    exact congrArg Fin.val he
  · simp [shop, unitJob, UnitJobs]

private theorem unit_disjoint (x y : ℕ) :
    Disjoint (Finset.Ico x (x + 1)) (Finset.Ico y (y + 1)) ↔ x ≠ y := by
  rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]

@[simp] private theorem shop_jobs (n : ℕ) (es : List (ℕ × ℕ)) :
    (shop n es).2.2.1.length = n := by simp [shop]

private theorem shop_job {n : ℕ} {es : List (ℕ × ℕ)}
    (j : Fin (shop n es).2.2.1.length) : (shop n es).2.2.1.get j = unitJob n := by
  rw [List.get_eq_getElem]
  exact List.getElem_replicate j.isLt

@[simp] private theorem shop_release {n : ℕ} {es : List (ℕ × ℕ)}
    (j : Fin (shop n es).2.2.1.length) : releaseDate (shop n es) j = 0 := by
  simp only [releaseDate, shop_job, unitJob]

@[simp] private theorem shop_due {n : ℕ} {es : List (ℕ × ℕ)}
    (j : Fin (shop n es).2.2.1.length) : dueDate (shop n es) j = n * 3 := by
  simp only [dueDate, shop_job, unitJob]

private theorem schedule_of_coloring {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n)
    {c : ℕ → Fin 3} (hc : ColProper c es) :
    MultiprocessorTaskOpenShopReleaseLateJobsFeasible (shop n es) := by
  let instPositive : NeZero n := ⟨by omega⟩
  let e : Fin n × Fin 3 ≃ Fin (shop n es).2.1.length := stageIndex es n
  let jobs := finCongr (shop_jobs n es)
  let slot (j : Fin (shop n es).2.2.1.length) (s : Fin (shop n es).2.1.length) :
      Fin (n * 3) :=
    let (v, a) := e.symm s
    finProdFinEquiv (v + jobs j, a - c v)
  have slot_eq (j k) (v w : Fin n) (a b : Fin 3)
      (h : (slot j (e (v, a))).val = (slot k (e (w, b))).val) :
      v + jobs j = w + jobs k ∧ a - c v = b - c w := by
    have hs : slot j (e (v, a)) = slot k (e (w, b)) := Fin.ext h
    exact Prod.mk.inj (finProdFinEquiv.injective (by
      simpa only [slot, Equiv.symm_apply_apply] using hs))
  refine ⟨fun j s => (slot j s).val, ⟨?_, ?_⟩, by simp, ?_⟩
  · intro j s t hst
    apply (unit_disjoint _ _).2
    intro he
    obtain ⟨⟨v, a⟩, rfl⟩ := e.surjective s
    obtain ⟨⟨w, b⟩, rfl⟩ := e.surjective t
    obtain ⟨hv, ha⟩ := slot_eq j j v w a b he
    have h : v = w := add_right_cancel hv
    subst w
    exact hst (congrArg e (Prod.ext rfl (sub_left_injective ha)))
  · intro j s k t hne hshare
    apply (unit_disjoint _ _).2
    intro he
    obtain ⟨⟨v, a⟩, rfl⟩ := e.surjective s
    obtain ⟨⟨w, b⟩, rfl⟩ := e.surjective t
    change (∃ m, m ∈ (stages es n).get (stageIndex es n (v, a)) ∧
      m ∈ (stages es n).get (stageIndex es n (w, b))) at hshare
    simp only [stageIndex_get, stage_share] at hshare
    obtain ⟨hv, ha⟩ := slot_eq j k v w a b he
    rcases hshare with h | ⟨rfl, hadj⟩
    · have hw : v = w := Fin.ext h
      subst w
      exact hne (Prod.ext (jobs.injective (add_left_cancel hv))
        (congrArg e (Prod.ext rfl (sub_left_injective ha))))
    · have hcolors : c v ≠ c w := by
        rcases hadj with h | h
        · exact hc _ h
        · exact (hc _ h).symm
      exact hcolors (sub_right_injective ha)
  · have hd (j) : completionTime (fun _ _ => 1) (fun j s => (slot j s).val) j ≤ n * 3 :=
      Finset.sup_le fun s _ => Nat.succ_le_of_lt (slot j s).isLt
    have hempty : (Finset.univ.filter fun j => dueDate (shop n es) j <
        completionTime (fun _ _ => 1) (fun j s => (slot j s).val) j) = ∅ := by
      ext j
      simp [not_lt.mpr (hd j)]
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

private theorem coloring_of_schedule {n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (h : MultiprocessorTaskOpenShopReleaseLateJobsFeasible (shop n es)) : ∃ c, ColProper c es := by
  classical
  obtain ⟨σ, hσ, -, hlate⟩ := h
  let e := stageIndex es n
  let jobs := finCongr (shop_jobs n es)
  have onTime (j) : completionTime (fun _ _ => 1) σ j ≤ n * 3 := by
    have hempty := Finset.card_eq_zero.mp (Nat.le_zero.mp hlate)
    by_contra! h
    have hj : j ∈ Finset.univ.filter
        (fun j => dueDate (shop n es) j < completionTime (fun _ _ => 1) σ j) := by simpa using h
    simp only [hempty, Finset.notMem_empty] at hj
  have inRange (j s) : σ j s < (stages es n).length := by
    rw [stages_length]
    exact Nat.lt_of_succ_le ((Finset.le_sup (f := fun s => σ j s + 1)
      (Finset.mem_univ s)).trans (onTime j))
  have allSlots (j) : Function.Surjective (fun s => (⟨σ j s, inRange j s⟩ :
      Fin (stages es n).length)) := by
    apply Finite.injective_iff_surjective.mp
    intro s t he
    by_contra h
    exact (unit_disjoint _ _).1 (hσ.1 j s t h) (congrArg Fin.val he)
  have zeroSlot (j : Fin n) : ∃ s, σ (jobs.symm j) s = 0 := by
    obtain ⟨s, hs⟩ := allSlots (jobs.symm j) ⟨0, by rw [stages_length]; omega⟩
    exact ⟨s, congrArg Fin.val hs⟩
  choose first hfirst using zeroSlot
  let vertex (j : Fin n) := (e.symm (first j)).1
  let color (j : Fin n) := (e.symm (first j)).2
  have atFirst (j) : e (vertex j, color j) = first j := e.apply_symm_apply _
  have separate (j k : Fin n) (hne : j ≠ k) :
      ¬ (∃ m, m ∈ stage es (vertex j) (color j) ∧ m ∈ stage es (vertex k) (color k)) := by
    intro h
    have hs : (∃ m, m ∈ (stages es n).get (first j) ∧
        m ∈ (stages es n).get (first k)) := by
      rw [← atFirst j, ← atFirst k]
      simpa only [e, stageIndex_get] using h
    have hne' : (jobs.symm j, first j) ≠ (jobs.symm k, first k) :=
      fun hh => hne (jobs.symm.injective (congrArg Prod.fst hh))
    exact (unit_disjoint _ _).1 (hσ.2 _ _ _ _ hne' hs) ((hfirst j).trans (hfirst k).symm)
  let owner := Equiv.ofBijective vertex ((Finite.injective_iff_bijective).mp fun j k h =>
    by_contradiction fun hne => separate j k hne (stage_share.mpr (.inl (congrArg Fin.val h))))
  refine ⟨fun v => if hv : v < n then color (owner.symm ⟨v, hv⟩) else 0, ?_⟩
  rintro ⟨u, v⟩ hmem
  obtain ⟨hu, hv, hne⟩ := hb _ hmem
  dsimp only at hu hv hne ⊢
  rw [dite_eq_left hu, dite_eq_left hv]
  let j := owner.symm ⟨u, hu⟩
  let k := owner.symm ⟨v, hv⟩
  have hju : vertex j = ⟨u, hu⟩ := owner.apply_symm_apply _
  have hkv : vertex k = ⟨v, hv⟩ := owner.apply_symm_apply _
  have hjk : j ≠ k := fun h =>
    hne (congrArg Fin.val (hju.symm.trans ((congrArg vertex h).trans hkv)))
  intro hcolor
  apply separate j k hjk
  apply stage_share.mpr
  exact Or.inr ⟨hcolor, Or.inl (by rwa [hju, hkv])⟩

/-! ### Writing the instance in polynomial time -/

open Computability
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyLengthLe polySize)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)

private theorem polyCongr {f g : Bits → Bits} (hf : IsPolyTime f)
    (h : ∀ s, f s = g s) : IsPolyTime g :=
  funext h ▸ hf

private theorem polyInput : IsPolyTime (fun s : Bits => s) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

-- A pass emits chunks in traversal order while its unread state decreases.
private def chunks (advance emit : Bits → Bits) (s : Bits) : Bits :=
  if _h : (advance s).length < s.length then emit s ++ chunks advance emit (advance s) else []
termination_by s.length
decreasing_by exact _h

private theorem polyChunks {advance emit : Bits → Bits}
    (ha : IsPolyTime advance) (he : IsPolyTime emit) : IsPolyTime (chunks advance emit) := by
  obtain ⟨p, hp⟩ := he.length_bound
  -- Each advance frees enough padding for its chunk. The size guard also covers
  -- bit strings that did not come from the initial state.
  let budget := Polynomial.X * p
  let buffer (s : Bits) := List.replicate (2 * budget.eval s.length) false
  have hbuffer : IsPolyTime buffer := by
    refine polyCongr (polySize (Polynomial.C 2 * budget)) fun s => ?_
    simp only [buffer, Polynomial.eval_mul, Polynomial.eval_C]
  let encode (s out : Bits) := delimit s ++ (delimit out ++ buffer s)
  let readOut := firstFrame ∘ afterFrame
  let build (t : Bits) := encode (advance (firstFrame t)) (readOut t ++ emit (firstFrame t))
  let step (t : Bits) :=
    if (advance (firstFrame t)).length < (firstFrame t).length ∧ (build t).length ≤ t.length
    then build t else t
  have hread : IsPolyTime readOut := polyAfterFrame.comp polyFirstFrame
  have hbuild : IsPolyTime build :=
    polyPack (polyFirstFrame.comp ha) (polyPack
      (polyAppend hread (polyFirstFrame.comp he))
      ((polyFirstFrame.comp ha).comp hbuffer))
  have hstep : IsPolyTime step := by
    have hshort := polyNotB ((polyPair (polyFirstFrame.comp ha) polyFirstFrame).comp polyLengthLe)
    have hfits := (polyPair polyInput hbuild).comp polyLengthLe
    convert polyIte (IsPolyTime.combine Bool.and hshort hfits) hbuild polyInput using 2 with t
    by_cases hlt : (advance (firstFrame t)).length < (firstFrame t).length
    · simp [step, hlt, not_le.mpr hlt]
    · simp [step, hlt, le_of_not_gt hlt]
  have hiter := hstep.iterate 0 fun t => by
    simp only [length_bitEncode_bits, Nat.add_zero, step]
    split <;> omega
  have hinit : IsPolyTime (fun s => encode s []) :=
    polyPack polyInput (polyPack (polyConst []) hbuffer)
  have advanceStep {s : Bits} (acc : Bits) (hlt : (advance s).length < s.length) :
      step (encode s acc) = encode (advance s) (acc ++ emit s) := by
    have hreserve : budget.eval (advance s).length + (emit s).length ≤ budget.eval s.length := by
      simp only [budget, Polynomial.eval_mul, Polynomial.eval_X]
      calc
        _ ≤ (advance s).length * p.eval s.length + p.eval s.length :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (TM2Composition.eval_mono p hlt.le)) (hp s)
        _ = ((advance s).length + 1) * p.eval s.length := by rw [Nat.add_mul, one_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ hlt
    have hfit : (encode (advance s) (acc ++ emit s)).length ≤ (encode s acc).length := by
      simp only [encode, buffer, List.length_append, length_delimit, List.length_replicate]
      omega
    simp only [step, build, encode, readOut, Function.comp_apply, firstFrame_delimit,
      afterFrame_delimit, hlt, true_and]
    exact ite_eq_left hfit
  have run (k : ℕ) (s acc : Bits) (hk : s.length ≤ k) :
      readOut (step^[k] (encode s acc)) = acc ++ chunks advance emit s := by
    induction k generalizing s acc with
    | zero =>
      rw [chunks, dite_eq_right (by omega : ¬ (advance s).length < s.length)]
      simp [readOut, encode]
    | succ k ih =>
      rw [chunks]
      by_cases hlt : (advance s).length < s.length
      · rw [dite_eq_left hlt, Function.iterate_succ_apply, advanceStep acc hlt, ih _ _ (by omega),
          List.append_assoc]
      · have hs : step (encode s acc) = encode s acc := by
          simp [step, encode, hlt]
        rw [dite_eq_right hlt, Function.iterate_fixed hs]
        simp [readOut, encode]
  refine polyCongr ((hinit.comp hiter).comp hread) ?_
  intro s
  change readOut (step^[(bitEncode (encode s [])).length + 1] (encode s [])) =
    chunks advance emit s
  simpa only [List.nil_append] using run _ s [] (by
    simp only [length_bitEncode_bits, encode, List.length_append, length_delimit]; omega)

private def unaryHead : Bits → Bits := List.takeWhile id
private def unaryRest (s : Bits) : Bits := (s.dropWhile id).tail

private theorem polyUnaryHead : IsPolyTime unaryHead := by
  let write : Bool → Bool → Bool × Bits := fun q b => (q && b, if q && b then [true] else [])
  have off (s : Bits) : scan write (fun _ => []) false s = [] := by
    induction s with
    | nil => rfl
    | cons _ s ih => exact ih
  refine polyCongr (polyScan write (fun _ => []) true) ?_
  intro s
  induction s with
  | nil => rfl
  | cons b s ih =>
    cases b with
    | false => exact off s
    | true => exact congrArg (true :: ·) ih

private theorem polyUnaryRest : IsPolyTime unaryRest := by
  let write : Bool → Bool → Bool × Bits := fun q b => (q && b, if q && b then [] else [b])
  have copy (s : Bits) : scan write (fun _ => []) false s = s := by
    induction s with
    | nil => rfl
    | cons b s ih => exact congrArg (b :: ·) ih
  have hdrop : IsPolyTime (List.dropWhile id : Bits → Bits) := by
    refine polyCongr (polyScan write (fun _ => []) true) ?_
    intro s
    induction s with
    | nil => rfl
    | cons b s ih =>
      cases b with
      | false => exact congrArg (false :: ·) (copy s)
      | true => exact ih
  exact hdrop.comp polyTail

private theorem unaryHead_unary (v : ℕ) (r : Bits) :
    unaryHead (List.replicate v true ++ false :: r) = List.replicate v true := by
  induction v with
  | zero => rfl
  | succ v ih =>
    change true :: unaryHead (List.replicate v true ++ false :: r) =
      true :: List.replicate v true
    rw [ih]

private theorem unaryRest_unary (v : ℕ) (r : Bits) :
    unaryRest (List.replicate v true ++ false :: r) = r :=
  congrArg List.tail (GraphColoring.Hardness.dropWhile_unary v r)

private def machinePayload (tag : ℕ) (s : Bits) := encodeNat (machine s.length tag)

private theorem polyMachine (tag : ℕ) : IsPolyTime (machinePayload tag) := by
  refine polyCongr
    (polyAppend (polySize (Polynomial.C 8 * Polynomial.X + Polynomial.C tag))
      (polyConst [true])) fun s => ?_
  simp only [machinePayload, machine, Emit3.encodeNat_two_pow, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]

private theorem polyBinaryLength : IsPolyTime (fun s : Bits => encodeNat s.length) := by
  apply Cslib.Complexity.Host.isPolyTime_reduction
    (c := UnaryNat.component false) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro s
  let S := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
    (s.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, -⟩ := UnaryNat.run_raw s.length [] false S
    (by simp [S, MetaMathlibExt.TM2Program.cnt])
    (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨w, U, by simpa [S, UnaryNat.component] using hr, by simpa using ho⟩

private theorem polySameLength {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => decide ((f s).length = (g s).length)) := by
  simpa only [Function.comp_apply, decode_encodeNat] using
    polyNatEq (hf.comp polyBinaryLength) (hg.comp polyBinaryLength)

private def nextEdge (s : Bits) : Bits :=
  delimit (firstFrame s) ++ unaryRest (unaryRest (afterFrame s))

private def edgeChunk (a : Fin 3) (s : Bits) : Bits :=
  let r := afterFrame s
  let v := (firstFrame s).length
  if v = (unaryHead r).length ∨ v = (unaryHead (unaryRest r)).length then
    delimit (machinePayload (4 + a.val) (unaryRest (unaryRest r)))
  else []

private theorem polyEdgeChunks (a : Fin 3) : IsPolyTime (chunks nextEdge (edgeChunk a)) := by
  have hr := polyAfterFrame.comp polyUnaryRest
  have htail := hr.comp polyUnaryRest
  apply polyChunks (polyPack polyFirstFrame htail)
  have h₁ := polySameLength polyFirstFrame (polyAfterFrame.comp polyUnaryHead)
  have h₂ := polySameLength polyFirstFrame (hr.comp polyUnaryHead)
  refine polyCongr (polyIte (IsPolyTime.combine Bool.or h₁ h₂)
    ((htail.comp (polyMachine (4 + a.val))).comp polyDelimit) (polyConst [])) fun s => ?_
  simp only [edgeChunk, Function.comp_apply, Bool.or_eq_true, decide_eq_true_eq]

private theorem edgeChunks_spec (v : ℕ) (a : Fin 3) (es : List (ℕ × ℕ)) :
    chunks nextEdge (edgeChunk a) (delimit (List.replicate v true) ++ edgeBits es) =
      bitEncode (edgeMachines v a es) := by
  induction es with
  | nil =>
    have h : nextEdge (delimit (List.replicate v true) ++ edgeBits []) =
        delimit (List.replicate v true) ++ edgeBits [] := by
      simp only [nextEdge, edgeBits, List.flatMap_nil, firstFrame_delimit, afterFrame_delimit,
        unaryRest, List.dropWhile_nil, List.tail_nil]
    rw [chunks, dite_eq_right (by rw [h]; exact Nat.lt_irrefl _)]
    rfl
  | cons e es ih =>
    obtain ⟨x, y⟩ := e
    have hstream : edgeBits ((x, y) :: es) =
        List.replicate x true ++ false :: (List.replicate y true ++ false :: edgeBits es) := by
      simp [edgeBits]
    let s := delimit (List.replicate v true) ++ edgeBits ((x, y) :: es)
    have ha : nextEdge s = delimit (List.replicate v true) ++ edgeBits es := by
      simp only [s, nextEdge, firstFrame_delimit, afterFrame_delimit, hstream, unaryRest_unary]
    have hlt : (nextEdge s).length < s.length := by
      rw [ha]
      simp only [s, List.length_append, edgeBits_pair_size]
      omega
    change chunks nextEdge (edgeChunk a) s = _
    rw [chunks, dite_eq_left hlt, ha, ih, edgeMachines]
    simp only [s, edgeChunk, machinePayload, firstFrame_delimit, afterFrame_delimit, hstream,
      unaryRest_unary, unaryHead_unary, List.length_replicate]
    split <;> simp [bitEncode_cons, BinaryNatEncoding.bitEncode_nat]

private def countdown (s : Bits) : Bits := delimit (firstFrame s).tail ++ afterFrame s

private theorem polyCountdown : IsPolyTime countdown :=
  polyPack (polyFirstFrame.comp polyTail) polyAfterFrame

private theorem countdown_unary (context : Bits) (n : ℕ) :
    countdown (delimit (List.replicate (n + 1) true) ++ context) =
      delimit (List.replicate n true) ++ context := by
  simp [countdown, List.replicate_succ]

private theorem countdown_short (context : Bits) (n : ℕ) :
    (countdown (delimit (List.replicate (n + 1) true) ++ context)).length <
      (delimit (List.replicate (n + 1) true) ++ context).length := by
  simp [countdown_unary]

private theorem chunks_countdown_nil (context : Bits) (emit : Bits → Bits) :
    chunks countdown emit (delimit [] ++ context) = [] := by
  have h : countdown (delimit [] ++ context) = delimit [] ++ context := by
    simp only [countdown, firstFrame_delimit, afterFrame_delimit, List.tail_nil]
  rw [chunks, dite_eq_right (by rw [h]; exact Nat.lt_irrefl _)]

private def stageChunk (a : Fin 3) (s : Bits) : Bits :=
  let v := (firstFrame s).tail
  delimit (delimit (machinePayload 0 v) ++
    (delimit (machinePayload (1 + a.val) v) ++
      chunks nextEdge (edgeChunk a) (delimit v ++ afterFrame s)))

private theorem polyStageChunk (a : Fin 3) : IsPolyTime (stageChunk a) := by
  have hv := polyFirstFrame.comp polyTail
  exact (polyPack (hv.comp (polyMachine 0))
    (polyPack (hv.comp (polyMachine (1 + a.val)))
      ((polyPack hv polyAfterFrame).comp (polyEdgeChunks a)))).comp polyDelimit

private theorem stageChunk_spec (es : List (ℕ × ℕ)) (v : ℕ) (a : Fin 3) :
    stageChunk a (delimit (List.replicate (v + 1) true) ++ edgeBits es) =
      delimit (bitEncode (stage es v a)) := by
  simp [stageChunk, machinePayload, List.replicate_succ, edgeChunks_spec, stage,
    bitEncode_cons, BinaryNatEncoding.bitEncode_nat]

private def stageBlock (s : Bits) := stageChunk 0 s ++ (stageChunk 1 s ++ stageChunk 2 s)

private theorem stages_stream (es : List (ℕ × ℕ)) (n : ℕ) :
    chunks countdown stageBlock (delimit (List.replicate n true) ++ edgeBits es) =
      bitEncode (stages es n) := by
  induction n with
  | zero => exact chunks_countdown_nil _ _
  | succ n ih =>
    rw [chunks, dite_eq_left (countdown_short _ _), countdown_unary, ih]
    simp [stageBlock, stageChunk_spec, stages, bitEncode_cons, List.append_assoc]

private theorem repeat_stream (context : Bits) (n : ℕ) :
    chunks countdown afterFrame (delimit (List.replicate n true) ++ context) =
      (List.replicate n context).flatten := by
  induction n with
  | zero => exact chunks_countdown_nil _ _
  | succ n ih =>
    rw [chunks, dite_eq_left (countdown_short _ _), countdown_unary, ih]
    simp [List.replicate_succ]

private def triple (s : Bits) : Bits := List.replicate (s.length * 3) false

private theorem polyTriple : IsPolyTime triple := by
  refine polyCongr (polySize (Polynomial.X * Polynomial.C 3)) fun s => ?_
  simp only [triple, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]

private def units (s : Bits) := scan (fun (_ : Unit) _ => ((), [true, true, false]))
  (fun _ => []) () s

private theorem units_spec (s : Bits) : units s = bitEncode (List.replicate s.length (1 : ℕ)) := by
  induction s with
  | nil => rfl
  | cons _ s ih =>
    change [true, true, false] ++ units s = _
    rw [ih, List.length_cons, List.replicate_succ, bitEncode_cons]
    rfl

private def jobStream (s : Bits) :=
  let t := triple s
  let job := delimit (units t) ++ (false :: encodeNat t.length)
  chunks countdown afterFrame (delimit s ++ delimit job)

private theorem polyJobStream : IsPolyTime jobStream := by
  have hjob : IsPolyTime (fun s =>
      delimit (units (triple s)) ++ (false :: encodeNat (triple s).length)) :=
    polyPack (polyTriple.comp (polyScan _ _ _))
      (polyAppend (polyConst [false]) (polyTriple.comp polyBinaryLength))
  exact (polyPack polyInput (hjob.comp polyDelimit)).comp
    (polyChunks polyCountdown polyAfterFrame)

private theorem jobStream_spec (n : ℕ) :
    jobStream (List.replicate n true) =
      bitEncode (List.replicate n (unitJob n)) := by
  rw [jobStream, repeat_stream, bitEncode_eq_flatMap, List.flatMap_replicate]
  simp only [units_spec, triple, List.length_replicate]
  rfl

private def convertGraph (s : Bits) : Bits :=
  delimit (machinePayload 0 s) ++
    (delimit (chunks countdown stageBlock (delimit (unaryHead s) ++ unaryRest s)) ++
      delimit (jobStream (unaryHead s)))

private theorem polyConvertGraph : IsPolyTime convertGraph :=
  polyPack (polyMachine 0) (polyPack ((polyPack polyUnaryHead polyUnaryRest).comp
    (polyChunks polyCountdown (polyAppend (polyStageChunk 0)
      (polyAppend (polyStageChunk 1) (polyStageChunk 2)))))
    ((polyUnaryHead.comp polyJobStream).comp polyDelimit))

private theorem encodeParts (m : ℕ) (ss : List (List ℕ)) (js : List (List ℕ × (ℕ × ℕ))) :
    bitEncode ((m, ss, js, 0) : MultiprocessorTaskOpenShopReleaseLateJobsInstance) =
      delimit (encodeNat m) ++ (delimit (bitEncode ss) ++ delimit (bitEncode js)) := by
  calc
    _ = delimit (encodeNat m) ++
        (delimit (bitEncode ss) ++ (delimit (bitEncode js) ++ encodeNat 0)) := rfl
    _ = _ := by
      have hzero : encodeNat 0 = [] := rfl
      rw [hzero, List.append_nil]

private theorem convertGraph_spec (n : ℕ) (es : List (ℕ × ℕ)) :
    convertGraph (encodeE n es) = bitEncode (shop n es) := by
  have hl : (encodeE n es).length = n + (edgeBits es).length + 1 := by
    simp only [encodeE_eq, List.length_append, List.length_replicate, List.length_cons]
    omega
  have hs : bitEncode (shop n es) =
      delimit (encodeNat (machine (n + (edgeBits es).length + 1) 0)) ++
        (delimit (bitEncode (stages es n)) ++ delimit (bitEncode (List.replicate n (unitJob n)))) :=
    encodeParts _ _ _
  rw [hs]
  simp only [convertGraph, machinePayload, hl]
  rw [encodeE_eq, unaryHead_unary, unaryRest_unary, stages_stream, jobStream_spec]

/-- **SAT reduces to `OMPT|r_i; p_ij = 1|∑ U_i`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Kravchenko (2000); Brucker and Knust, *Complexity results
for scheduling problems*; Brucker (2004), Chapter 11. -/
public theorem satDec_polyManyOneRed_multiprocessorTaskOpenShopReleaseLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multiprocessorTaskOpenShopReleaseLateJobsDec := by
  let addVertex : Bits → Bits := fun s => true :: s
  have hv : IsPolyTime addVertex := polyAppend (polyConst [true]) polyInput
  refine ⟨convertGraph ∘ addVertex ∘ reduceCol,
    (isPolyTime_reduceCol.comp hv).comp polyConvertGraph, fun s => ?_⟩
  obtain ⟨n, es, hs, hb⟩ := GraphColoring.Hardness.reduceCol_range s
  have hadd : addVertex (encodeE n es) = encodeE (n + 1) es := by
    simp [addVertex, encodeE_eq, List.replicate_succ]
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hs, hadd,
    convertGraph_spec, Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hr,
    colorable_iff_exists_colProper hb]
  simp only [multiprocessorTaskOpenShopReleaseLateJobsDec, bitDecode_bitEncode, decide_eq_true_eq,
    shop_wellFormed (Nat.succ_pos n) es, true_and]
  constructor
  · rintro ⟨c, hc⟩
    exact schedule_of_coloring (Nat.succ_pos n) hc
  · apply coloring_of_schedule (Nat.succ_pos n)
    intro e hm
    obtain ⟨hu, ht, hn⟩ := hb e hm
    exact ⟨by omega, by omega, hn⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopReleaseLateJobs
