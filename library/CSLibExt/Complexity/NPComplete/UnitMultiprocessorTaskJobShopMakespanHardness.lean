/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Sort

/-!
# SAT reduces to MULTIPROCESSOR-TASK JOB SHOP `JMPT2|p_ij=1|C_max`

`satDec_polyManyOneRed_unitMultiprocessorTaskJobShopMakespan` is a polynomial-time many-one
reduction from SAT to the job shop with unit-time multiprocessor tasks on two processors and a
bound on the makespan. The module `UnitMultiprocessorTaskJobShopMakespanDefs` states the problem
and lists its sources.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespan

open UnitMultiPurposeJobShopMakespan (UnitMultiPurposeJobShopInstance Operation)
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible)
open BitstringEncoding Cslib.Complexity.PolynomialEncoding

/-! ### Interleavings -/

section
variable {ι α : Type} [DecidableEq ι]

-- The letters with label `j` of a labelled word.
private def part (l : List (ι × α)) (j : ι) : List α := (l.filter (·.1 = j)).map Prod.snd

-- The word `w` interleaves the words `p j`: its letters can be labelled so that, for every `j`,
-- the letters labelled `j` spell `p j`.
private def Merges (w : List α) (p : ι → List α) : Prop :=
  ∃ l : List (ι × α), l.map Prod.snd = w ∧ part l = p

private theorem part_append (l m : List (ι × α)) (j : ι) :
    part (l ++ m) j = part l j ++ part m j := by
  simp [part]

private theorem sum_countP [Fintype ι] (Q : α → Bool) (l : List (ι × α)) :
    ∑ j, (part l j).countP Q = (l.map Prod.snd).countP Q := by
  induction l with
  | nil => simp [part]
  | cons x l ih =>
    have h (j : ι) : (part (x :: l) j).countP Q =
        (part l j).countP Q + if x.1 = j then (if Q x.2 then 1 else 0) else 0 := by
      by_cases h : x.1 = j <;> simp [part, h, List.countP_cons]
    simp [h, Finset.sum_add_distrib, ih, List.countP_cons]

private theorem Merges.sum_length [Fintype ι] {w : List α} {p : ι → List α} (h : Merges w p) :
    ∑ j, (p j).length = w.length := by
  obtain ⟨l, rfl, rfl⟩ := h
  simpa using sum_countP (fun _ => true) l

-- An interleaving to `u ++ v` cuts every word in two: the first parts have together the letters of
-- `u`, and the second parts interleave to `v`.
private theorem Merges.split [Fintype ι] {u v : List α} {p : ι → List α} (h : Merges (u ++ v) p) :
    ∃ c r : ι → List α, (∀ j, p j = c j ++ r j) ∧ Merges v r ∧
      ∀ Q, ∑ j, (c j).countP Q = u.countP Q := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨l₁, l₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hl
  exact ⟨part l₁, part l₂, part_append l₁ l₂, ⟨l₂, rfl, rfl⟩, fun Q => sum_countP Q l₁⟩

-- Put the letter `a` in front of the words with index in `T`.
private theorem Merges.replicate {v : List α} {r : ι → List α} (h : Merges v r) (a : α)
    (T : Finset ι) {p : ι → List α} (hT : ∀ j ∈ T, p j = a :: r j) (hn : ∀ j ∉ T, p j = r j) :
    Merges (List.replicate T.card a ++ v) p := by
  obtain ⟨l, rfl, rfl⟩ := h
  refine ⟨T.toList.map (·, a) ++ l, by simp [Function.comp_def, List.map_const'],
    funext fun j => ?_⟩
  have h : part (T.toList.map (·, a)) j = if j ∈ T then [a] else [] := by
    simp only [part, List.filter_map, Function.comp_def, List.filter_eq, T.nodup_toList.count,
      Finset.mem_toList]
    split_ifs <;> rfl
  rw [part_append, h]
  split_ifs with hj
  · exact (hT j hj).symm
  · exact (hn j hj).symm

-- Put in front of every word `r j` the letters `a` of `l` with `m j a`.
private theorem Merges.filter [Fintype ι] {v : List α} {r : ι → List α} (h : Merges v r)
    (m : ι → α → Prop) [∀ j a, Decidable (m j a)] (l : List α) :
    Merges ((l.flatMap fun a => List.replicate (Finset.univ.filter (m · a)).card a) ++ v)
      fun j => l.filter (m j) ++ r j := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    rw [List.flatMap_cons, List.append_assoc]
    refine ih.replicate a _ (fun j hj => ?_) fun j hj => ?_ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj <;> simp [hj]

private theorem Merges.flatMap {w : List α} {p : ι → List α} (h : Merges w p) {β : Type}
    (f : α → List β) : Merges (w.flatMap f) fun j => (p j).flatMap f := by
  obtain ⟨l, rfl, rfl⟩ := h
  refine ⟨l.flatMap fun x => (f x.2).map (x.1, ·), ?_, funext fun j => ?_⟩
  · simp [List.map_flatMap, List.flatMap_map, Function.comp_def]
  · induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, part_append, ih]
      by_cases h : x.1 = j <;> simp [part, h, List.filter_map, Function.comp_def]

-- An interleaving gives the letters of all words their positions in `w`.
private theorem Merges.positions {w : List α} {p : ι → List α} (h : Merges w p) :
    ∃ σ : ι → ℕ → ℕ, (∀ j, StrictMono (σ j)) ∧
      (∀ i j k l, k < (p i).length → l < (p j).length → σ i k = σ j l → i = j) ∧
      ∀ j k, k < (p j).length → w[σ j k]? = (p j)[k]? := by
  obtain ⟨l, rfl, rfl⟩ := h
  choose σ hσ using fun j => List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp
    (List.filter_sublist (p := fun x : ι × α => decide (x.1 = j)) (l := l))
  refine ⟨fun j => σ j, fun j => (σ j).strictMono, fun i j k m hk hm he => ?_,
    fun j k _ => by simp [part, hσ]⟩
  have h := (hσ i k).trans ((congrArg (l[·]?) he).trans (hσ j m).symm)
  rw [part, List.length_map] at hk
  rw [List.getElem?_eq_getElem hk] at h
  have h₁ := List.of_mem_filter (List.getElem_mem hk)
  have h₂ := List.of_mem_filter (List.mem_of_getElem? h.symm)
  exact (of_decide_eq_true h₁).symm.trans (of_decide_eq_true h₂)

-- Conversely, such positions give an interleaving if the words have as many letters as `w`.
private theorem merges_of_positions [Fintype ι] {w : List α} {p : ι → List α}
    (σ : (j : ι) → Fin (p j).length → ℕ) (hm : ∀ j, StrictMono (σ j))
    (hi : ∀ i j k l, σ i k = σ j l → i = j) (hw : ∀ j k, w[σ j k]? = some (p j)[k])
    (hl : ∑ j, (p j).length = w.length) : Merges w p := by
  let f (t : (j : ι) × Fin (p j).length) : Fin w.length :=
    ⟨σ t.1 t.2, (List.getElem?_eq_some_iff.mp (hw t.1 t.2)).1⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, by simpa using hl⟩
    rintro ⟨i, k⟩ ⟨j, l⟩ h
    obtain rfl := hi i j k l (congrArg Fin.val h)
    exact congrArg (Sigma.mk i) ((hm i).injective (congrArg Fin.val h))
  let e := Equiv.ofBijective f hf
  refine ⟨(List.finRange w.length).map fun t => ((e.symm t).1, w[t.1]),
    by simp [Function.comp_def], funext fun j => ?_⟩
  have h : (List.finRange w.length).filter (fun t => (e.symm t).1 = j) =
      List.ofFn fun k => f ⟨j, k⟩ := by
    refine ((List.pairwise_lt_finRange _).filter _).sortedLT.eq_of_mem_iff
      (StrictMono.sortedLT_ofFn fun k l h => hm j h) fun t => ?_
    obtain ⟨⟨i, k⟩, rfl⟩ := e.surjective t
    simp only [List.mem_filter, List.mem_finRange, true_and, e.symm_apply_apply,
      decide_eq_true_eq, List.mem_ofFn]
    exact ⟨by rintro rfl; exact ⟨k, rfl⟩, fun ⟨m, h⟩ => (congrArg Sigma.fst (e.injective h)).symm⟩
  simp only [part, List.filter_map, Function.comp_def, h, List.map_ofFn]
  exact (congrArg List.ofFn (funext fun k => (List.getElem?_eq_some_iff.mp (hw j k)).2)).trans
    List.ofFn_getElem

private theorem merges_map_iff {β : Type} {w : List α} {l : List β} {f : β → List α} :
    (Merges w fun j : Fin (l.map f).length => (l.map f)[j.1]) ↔
      Merges w fun j : Fin l.length => f l[j.1] := by
  have h {m n : ℕ} (h : m = n) {p : Fin m → List α} {r : Fin n → List α}
      (hp : ∀ k hm hn, p ⟨k, hm⟩ = r ⟨k, hn⟩) : Merges w p ↔ Merges w r := by
    subst h
    rw [show p = r from funext fun j => hp j _ _]
  exact h (List.length_map _) fun k _ _ => List.getElem_map ..
end

/-! ### Two-letter codes of symbols -/

-- The code of the symbol `a`: `S + a` tasks on processor `1`, then as many on processor `2`.
private def code (S a : ℕ) : List (List ℕ) :=
  List.replicate (S + a) [1] ++ List.replicate (S + a) [2]

private theorem count_code (S a : ℕ) :
    (code S a).count [1] = S + a ∧ (code S a).count [2] = S + a := by
  simp [code, List.count_replicate]

private theorem le_count_coded {S : ℕ} {l : List ℕ} (h : l ≠ []) :
    S ≤ (l.flatMap (code S)).count [1] := by
  obtain ⟨b, t, rfl⟩ := List.exists_cons_of_ne_nil h
  rw [List.flatMap_cons, List.count_append, (count_code S b).1]
  omega

private theorem mem_coded {S : ℕ} {l : List ℕ} : ∀ μ ∈ l.flatMap (code S), μ = [1] ∨ μ = [2] := by
  simp only [List.mem_flatMap, code, List.mem_append]
  rintro μ ⟨a, -, h | h⟩
  · exact .inl (List.eq_of_mem_replicate h)
  · exact .inr (List.eq_of_mem_replicate h)

-- A prefix of a coded word has at least as many letters `[1]` as `[2]`, with equality only if it
-- codes a prefix of the word.
private theorem prefix_coded {S : ℕ} (hS : 0 < S) {q : List ℕ} {c r : List (List ℕ)}
    (h : q.flatMap (code S) = c ++ r) :
    c.count [2] ≤ c.count [1] ∧ (c.count [2] = c.count [1] →
      ∃ e s, q = e ++ s ∧ c = e.flatMap (code S) ∧ r = s.flatMap (code S)) := by
  induction q generalizing c with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact ⟨le_rfl, fun _ => ⟨[], [], rfl, rfl, rfl⟩⟩
  | cons b q ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨d, rfl, hd⟩ | ⟨d, hc, rfl⟩ := List.append_eq_append_iff.mp h
    · have hb := count_code S b
      obtain ⟨hle, he⟩ := ih hd
      simp only [List.count_append, hb]
      refine ⟨by omega, fun h => ?_⟩
      obtain ⟨e, s, rfl, rfl, rfl⟩ := he (by omega)
      exact ⟨b :: e, s, rfl, rfl, rfl⟩
    · have hcount : c.count [1] = min c.length (S + b) ∧
          c.count [2] = min (c.length - (S + b)) (S + b) := by
        rw [List.prefix_iff_eq_take.mp ⟨d, hc.symm⟩]
        simp only [code, List.take_append, List.take_replicate, List.count_append,
          List.count_replicate, List.length_append, List.length_replicate, BEq.rfl, ↓reduceIte,
          List.cons_beq_cons, Nat.reduceBEq, Bool.and_true, Bool.false_eq_true, add_zero, zero_add]
        omega
      have hlen := congrArg List.length hc
      simp only [code, List.length_append, List.length_replicate] at hlen
      refine ⟨by omega, fun h => ?_⟩
      obtain rfl | rfl : c = [] ∨ d = [] := by
        simp only [← List.length_eq_zero_iff]
        omega
      · exact ⟨[], b :: q, rfl, rfl, by rw [List.flatMap_cons, hc]; rfl⟩
      · exact ⟨[b], q, rfl, by simpa using hc.symm, rfl⟩

-- If all symbols of `w` are below `S`, coded words interleave to the coded `w` if and only if the
-- words interleave to `w`.
private theorem merges_coded_iff {ι : Type} [DecidableEq ι] [Finite ι] {S : ℕ} {w : List ℕ}
    {p : ι → List ℕ} (hS : 0 < S) (hw : ∀ a ∈ w, a < S) :
    Merges (w.flatMap (code S)) (fun j => (p j).flatMap (code S)) ↔ Merges w p := by
  have := Fintype.ofFinite ι
  refine ⟨fun h => ?_, fun h => h.flatMap _⟩
  induction w generalizing p with
  | nil =>
    obtain ⟨l, hl, hp⟩ := h
    obtain rfl := List.map_eq_nil_iff.mp hl
    refine ⟨[], rfl, funext fun j => (by_contra fun h => hS.not_ge ?_ : p j = []).symm⟩
    exact (le_count_coded h).trans_eq (by rw [← congrFun hp j]; rfl)
  | cons a w ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨c, r, hp, hr, hc⟩ := h.split
    have h₁ : ∑ j, (c j).count [1] = S + a := (hc _).trans (count_code S a).1
    have h₂ : ∑ j, (c j).count [2] = S + a := (hc _).trans (count_code S a).2
    choose e s hq hce hrs using fun j => (prefix_coded hS (hp j)).2
      ((Finset.sum_eq_sum_iff_of_le fun j _ => (prefix_coded hS (hp j)).1).mp
        (h₂.trans h₁.symm) j (Finset.mem_univ j))
    have haS := hw a List.mem_cons_self
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₁.trans_ne (by omega))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h₁
    obtain ⟨b, t, hbt⟩ := List.exists_cons_of_ne_nil (l := e j) fun h => hj (by rw [hce, h]; rfl)
    rw [hce j, hbt, List.flatMap_cons, List.count_append, (count_code S b).1] at h₁
    have ht : t = [] := by_contra fun h => by
      have := le_count_coded (S := S) h
      omega
    have hother (i : ι) (hi : i ∈ Finset.univ.erase j) : e i = [] := by_contra fun h => by
      have := (le_count_coded (S := S) h).trans ((congrArg (List.count [1]) (hce i)).ge.trans
        (Finset.single_le_sum (f := fun i => (c i).count [1]) (fun _ _ => Nat.zero_le _) hi))
      omega
    rw [Finset.sum_eq_zero fun i hi => by rw [hce, hother i hi]; rfl, ht] at h₁
    obtain rfl : a = b := Nat.add_left_cancel h₁.symm
    rw [show r = _ from funext hrs] at hr
    exact (ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)) hr).replicate a {j}
      (fun i hi => by rw [Finset.mem_singleton.mp hi, hq, hbt, ht]; rfl)
      (fun i hi => by rw [hq, hother i (by simpa using hi)]; rfl)

/-! ### Schedules with one full-length job -/

-- The processor that a task on one processor leaves free.
private def other (μ : List ℕ) : List ℕ := μ.map (3 - ·)

private theorem share_iff {μ ν : List ℕ} (hμ : μ = [1] ∨ μ = [2]) (hν : ν = [1] ∨ ν = [2]) :
    ((∃ M, M ∈ μ ∧ M ∈ ν) ↔ μ = ν) ∧ ((∃ M, M ∈ other μ ∧ M ∈ ν) ↔ μ ≠ ν) := by
  obtain rfl | rfl := hμ <;> obtain rfl | rfl := hν <;> simp [other]

-- The task `t` of the first job is on the processor other than `w[t]`, the words `ps` are the
-- other jobs, and the deadline is the length of `w`.
private def shop (w : List (List ℕ)) (ps : List (List (List ℕ))) :
    UnitMultiPurposeJobShopInstance :=
  (2, w.map other :: ps, w.length)

private theorem wellFormed_shop {w : List (List ℕ)} {ps : List (List (List ℕ))}
    (hw : w ≠ [] ∧ ∀ μ ∈ w, μ = [1] ∨ μ = [2])
    (hp : ∀ p ∈ ps, p ≠ [] ∧ ∀ μ ∈ p, μ = [1] ∨ μ = [2]) : WellFormed (shop w ps) := by
  have h : ∀ job ∈ (shop w ps).2.1, job ≠ [] ∧ ∀ μ ∈ job, μ = [1] ∨ μ = [2] := by
    refine List.forall_mem_cons.mpr ⟨⟨by simpa using hw.1, fun μ hμ => ?_⟩, hp⟩
    obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hμ
    obtain rfl | rfl := hw.2 ν hν <;> simp [other]
  refine ⟨rfl, fun job hj => (h job hj).1, fun job hj μ hμ => ?_, fun job hj μ hμ M hM => ?_⟩ <;>
    obtain rfl | rfl := (h job hj).2 μ hμ <;> simp_all [shop]

private theorem start_add_le {i : UnitMultiPurposeJobShopInstance} {σ : Operation i → ℕ}
    (h : IsUnitMPTSchedule i σ) (j : Fin i.2.1.length) {k l : Fin (i.2.1.get j).length}
    (hkl : k.1 ≤ l.1) : σ ⟨j, k⟩ + l.1 ≤ σ ⟨j, l⟩ + k.1 := by
  obtain ⟨b, hb⟩ := l
  dsimp only at hkl ⊢
  induction b, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have h₁ := h.2 j ⟨b, by omega⟩ ⟨b + 1, hb⟩ rfl
    have h₂ := ih (by omega)
    omega

-- If the other jobs have as many tasks as the first job, the shop is feasible if and only if their
-- words interleave to `w`.
private theorem shop_feasible_iff {w : List (List ℕ)} {ps : List (List (List ℕ))}
    (hw : ∀ μ ∈ w, μ = [1] ∨ μ = [2]) (hp : ∀ p ∈ ps, ∀ μ ∈ p, μ = [1] ∨ μ = [2])
    (ht : ps.flatten.length = w.length) :
    UnitMultiprocessorTaskJobShopMakespanFeasible (shop w ps) ↔
      Merges w fun j : Fin ps.length => ps[j.1] := by
  let first : Fin (shop w ps).2.1.length := (0 : Fin (ps.length + 1))
  have hfirst : ((shop w ps).2.1.get first).length = w.length := List.length_map ..
  constructor
  · rintro ⟨σ, h, hend⟩
    have hle (j : Fin (shop w ps).2.1.length) (k : Fin ((shop w ps).2.1.get j).length) :
        σ ⟨j, k⟩ + ((shop w ps).2.1.get j).length ≤ w.length + k := by
      have hk := k.2
      let l : Fin ((shop w ps).2.1.get j).length := ⟨((shop w ps).2.1.get j).length - 1, by omega⟩
      have h₁ : _ ≤ w.length := hend j l (Nat.sub_add_cancel (by omega))
      have h₂ := start_add_le h j (k := k) (l := l) (Nat.le_sub_one_of_lt hk)
      dsimp only [l] at h₁ h₂
      omega
    have hclock {a : ℕ} (ha : a < w.length) : σ ⟨first, ⟨a, hfirst ▸ ha⟩⟩ = a := by
      have h₁ := start_add_le h first (k := ⟨0, by omega⟩) (l := ⟨a, hfirst ▸ ha⟩) a.zero_le
      have h₂ := hle first ⟨a, hfirst ▸ ha⟩
      dsimp only at h₁ h₂
      omega
    have hlt (j : Fin ps.length) (k : Fin ps[j.1].length) : σ ⟨j.succ, k⟩ < w.length := by
      have h : _ + ps[j.1].length ≤ w.length + k.1 := hle j.succ k
      omega
    have hletter (j : Fin ps.length) (k : Fin ps[j.1].length) :
        w[σ ⟨j.succ, k⟩]'(hlt j k) = ps[j.1][k] := by
      by_contra hne
      refine h.1 ⟨first, ⟨_, hfirst ▸ hlt j k⟩⟩ ⟨j.succ, k⟩
        (fun h => Fin.succ_ne_zero j (congrArg Sigma.fst h).symm) ?_ (hclock (hlt j k))
      have h := (share_iff (hw _ (List.getElem_mem (hlt j k)))
        (hp _ (List.getElem_mem j.2) _ (List.getElem_mem k.2))).2.mpr hne
      rwa [← List.getElem_map other (h := hfirst ▸ hlt j k)] at h
    refine merges_of_positions (fun j k => σ ⟨j.succ, k⟩) (fun j k l hkl => ?_)
      (fun i j k l he => ?_) (fun j k => List.getElem?_eq_some_iff.mpr ⟨hlt j k, hletter j k⟩) ?_
    · have h₁ := start_add_le h j.succ hkl.le
      have h₂ : k.1 < l.1 := hkl
      dsimp only
      omega
    · by_contra hne
      refine h.1 ⟨i.succ, k⟩ ⟨j.succ, l⟩
        (fun h => hne (Fin.succ_injective _ (congrArg Sigma.fst h))) ?_ he
      refine (share_iff (hp _ (List.getElem_mem i.2) _ (List.getElem_mem k.2))
        (hp _ (List.getElem_mem j.2) _ (List.getElem_mem l.2))).1.mpr ?_
      have h := hletter i k
      simp only [he] at h
      exact h.symm.trans (hletter j l)
    · rw [Fin.sum_univ_fun_getElem ps List.length, ← List.length_flatten, ht]
  · intro h
    obtain ⟨σ, hm, hi, hl⟩ := h.positions
    have hletter {j : Fin ps.length} {k : ℕ} (hk : k < ps[j.1].length) :
        ∃ h : σ j k < w.length, w[σ j k] = ps[j.1][k] :=
      List.getElem?_eq_some_iff.mp ((hl j k hk).trans (List.getElem?_eq_getElem hk))
    have hclock {a : ℕ} (ha : a < (w.map other).length) {j : Fin ps.length} {k : ℕ}
        (hk : k < ps[j.1].length) (he : a = σ j k) :
        ¬∃ M, M ∈ (w.map other)[a] ∧ M ∈ ps[j.1][k] := by
      subst he
      obtain ⟨h, he⟩ := hletter hk
      rw [List.getElem_map, ← he, (share_iff (hw _ (List.getElem_mem h))
        (hw _ (List.getElem_mem h))).2]
      exact fun h => h rfl
    refine ⟨fun t => Fin.cases (motive := fun _ => ℕ → ℕ) id σ t.1 t.2.1, ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨j, k, hk⟩ ⟨j', k', hk'⟩ hne hsh he
      change Fin (ps.length + 1) at j j'
      cases j using Fin.cases <;> cases j' using Fin.cases
      · exact hne (congrArg (Sigma.mk first) (Fin.ext he))
      · exact hclock hk hk' he hsh
      · exact hclock hk' hk he.symm (hsh.imp fun _ => And.symm)
      · obtain rfl := hi _ _ k k' hk hk' he
        exact hne (congrArg (Sigma.mk _) (Fin.ext ((hm _).injective he)))
    · rintro j k k' (hkk : k'.1 = k.1 + 1)
      change Fin (ps.length + 1) at j
      dsimp only
      cases j using Fin.cases
      · exact hkk.ge
      · exact hkk ▸ hm _ (Nat.lt_succ_self k.1)
    · rintro j k -
      change Fin (ps.length + 1) at j
      cases j using Fin.cases
      · exact k.2.trans_eq hfirst
      · exact (hletter k.2).1

/-! ### Exact covers as interleavings -/

-- The elements below `M` of the set `s`, in increasing order.
private def row (M : ℕ) (s : List ℕ) : List ℕ := (List.range M).filter (· ∈ s)

-- The sets in `C`, the empty set and the singletons of all `3 * q` elements.
private def sets (q : ℕ) (C : List (List ℕ)) : List (List ℕ) :=
  C ++ [] :: (List.range (3 * q)).map fun a => [a]

-- The word of the set `s`: the symbol `3 * q`, then the elements of `s`.
private def jobWord (q : ℕ) (s : List ℕ) : List ℕ := 3 * q :: row (3 * q) s

-- The symbol `3 * q` occurs `q` times, every element once, then `3 * q` once for each remaining
-- set, and every element once for each set in `C` that contains it.
private def clockWord (q : ℕ) (C : List (List ℕ)) : List ℕ :=
  List.replicate q (3 * q) ++ (List.range (3 * q) ++
    (List.replicate ((sets q C).length - q) (3 * q) ++
      (List.range (3 * q)).flatMap fun a => C.flatMap fun s => if a ∈ s then [a] else []))

private theorem flatMap_mem (C : List (List ℕ)) (a : ℕ) :
    (C.flatMap fun s => if a ∈ s then [a] else []) = List.replicate (C.countP (a ∈ ·)) a := by
  induction C with
  | nil => rfl
  | cons s C ih => by_cases h : a ∈ s <;> simp [h, ih, List.replicate_succ]

private theorem card_mem_sets {q a : ℕ} (C : List (List ℕ)) (ha : a < 3 * q) :
    (Finset.univ.filter fun j : Fin (sets q C).length => a ∈ (sets q C)[j.1]).card =
      C.countP (a ∈ ·) + 1 := by
  have h₁ := List.countP_ofFn (fun j : Fin (sets q C).length => (sets q C)[j.1]) (a ∈ ·)
  have h₂ := List.count_eq_one_of_mem (List.nodup_range (n := 3 * q)) (List.mem_range.mpr ha)
  simp only [List.ofFn_getElem, decide_eq_true_eq] at h₁
  rw [← h₁]
  simpa [sets, List.countP_map, Function.comp_def, List.count, eq_comm, Bool.beq_eq_decide_eq]
    using h₂

private theorem merges_of_cover {q : ℕ} {C : List (List ℕ)} {T : Finset (Fin (sets q C).length)}
    (hq : T.card = q) (hT : ∀ a < 3 * q, (T.filter fun j => a ∈ (sets q C)[j.1]).card = 1) :
    Merges (clockWord q C) fun j : Fin (sets q C).length => jobWord q (sets q C)[j.1] := by
  have h₄ := Merges.filter (v := []) (r := fun _ => []) ⟨[], rfl, rfl⟩
    (fun j a => j ∉ T ∧ a ∈ (sets q C)[j.1]) (List.range (3 * q))
  have h₃ := h₄.replicate (3 * q) Tᶜ (p := fun j => if j ∈ T then [] else jobWord q (sets q C)[j.1])
    (fun j hj => by simp [Finset.mem_compl.mp hj, jobWord, row]) (fun j hj => by simp_all)
  have h₂ := h₃.filter (fun j a => j ∈ T ∧ a ∈ (sets q C)[j.1]) (List.range (3 * q))
  have h₁ := h₂.replicate (3 * q) T (p := fun j => jobWord q (sets q C)[j.1])
    (fun j hj => by simp [hj, jobWord, row]) (fun j hj => by simp [hj])
  have once {a : ℕ} (ha : a ∈ List.range (3 * q)) :
      (Finset.univ.filter fun j => j ∈ T ∧ a ∈ (sets q C)[j.1]).card = 1 := by
    rw [← hT a (List.mem_range.mp ha)]
    exact congrArg Finset.card (by ext; simp)
  convert h₁ using 1
  rw [clockWord, hq, Finset.card_compl, hq, Fintype.card_fin, List.append_nil]
  congr 2
  · exact (List.flatMap_singleton' _).symm.trans
      (List.flatMap_congr fun a ha => by rw [once ha, List.replicate_one])
  · congr 1
    refine List.flatMap_congr fun a ha => ?_
    rw [flatMap_mem]
    congr 1
    have h := card_mem_sets C (List.mem_range.mp ha)
    rw [← Finset.card_filter_add_card_filter_not (· ∈ T), Finset.filter_filter,
      Finset.filter_filter] at h
    have := once ha
    simp only [and_comm] at h this ⊢
    omega

private theorem cover_of_merges {q : ℕ} {C : List (List ℕ)}
    (h : Merges (clockWord q C) fun j : Fin (sets q C).length => jobWord q (sets q C)[j.1]) :
    ∃ T : Finset (Fin (sets q C).length), T.card = q ∧
      ∀ a < 3 * q, ∃ j ∈ T, a ∈ (sets q C)[j.1] := by
  obtain ⟨c, r, hp, hr, hc⟩ := h.split
  obtain ⟨c', r', hr', -, hc'⟩ := hr.split
  refine ⟨Finset.univ.filter fun j => 3 * q ∈ c j, ?_, fun a ha => ?_⟩
  · rw [Finset.card_filter]
    refine (Finset.sum_congr rfl fun j _ => (List.Nodup.count ?_).symm).trans
      ((hc (· == 3 * q)).trans List.count_replicate_self)
    have h : (jobWord q (sets q C)[j.1]).Nodup :=
      List.nodup_cons.mpr ⟨by simp [row], List.nodup_range.filter _⟩
    exact (List.nodup_append.mp (hp j ▸ h)).1
  · have h₁ : ∑ j, (c' j).count a = 1 :=
      (hc' _).trans (List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr ha))
    have h₀ : ∑ j, (c' j).count (3 * q) = 0 :=
      (hc' _).trans (List.count_eq_zero_of_not_mem (by simp))
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₁.trans_ne one_ne_zero)
    have haj := List.count_pos_iff.mp (Nat.pos_of_ne_zero hj)
    have hqj := List.count_eq_zero.mp (Finset.sum_eq_zero_iff.mp h₀ j (Finset.mem_univ j))
    have hpj := hp j
    rw [hr' j, jobWord] at hpj
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, ?_⟩
    · cases hcj : c j with
      | nil =>
        obtain ⟨b, t, hbt⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem haj)
        rw [hcj, hbt, List.nil_append, List.cons_append, List.cons.injEq] at hpj
        exact absurd (by simp [hbt, hpj.1]) hqj
      | cons b t =>
        rw [hcj, List.cons_append, List.cons.injEq] at hpj
        simp [hpj.1]
    · have h : a ∈ 3 * q :: row (3 * q) (sets q C)[j.1] := by simp [hpj, haj]
      simpa [row, ha.ne, ha] using h

private theorem sum_card_mem {β : Type} (T : Finset β) (g : β → List ℕ) (M : ℕ) :
    ∑ a ∈ Finset.range M, (T.filter fun j => a ∈ g j).card = ∑ j ∈ T, (row M (g j)).length := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm

private theorem mem_sets {q : ℕ} {C : List (List ℕ)} {s : List ℕ} (hs : s ∈ sets q C) :
    s ∈ C ∨ (row (3 * q) s).length ≤ 1 := by
  simp only [sets, List.mem_append, List.mem_cons, List.mem_map] at hs
  obtain hs | rfl | ⟨a, -, rfl⟩ := hs
  · exact .inl hs
  · exact .inr (by simp [row])
  · right
    have h := List.nodup_iff_count_le_one.mp (List.nodup_range (n := 3 * q)) a
    rw [List.count_eq_length_filter] at h
    simpa [row, Bool.beq_eq_decide_eq] using h

-- If `q` of the sets cover all elements, they cover each element once and lie in `C`.
private theorem once_of_cover {q : ℕ} {C : List (List ℕ)}
    (hC : ∀ s ∈ C, (row (3 * q) s).length = 3) {T : Finset (Fin (sets q C).length)}
    (hq : T.card = q) (hT : ∀ a < 3 * q, ∃ j ∈ T, a ∈ (sets q C)[j.1]) :
    (∀ a < 3 * q, (T.filter fun j => a ∈ (sets q C)[j.1]).card = 1) ∧
      ∀ j ∈ T, (sets q C)[j.1] ∈ C := by
  have hle (j : Fin (sets q C).length) (_ : j ∈ T) : (row (3 * q) (sets q C)[j.1]).length ≤ 3 :=
    (mem_sets (List.getElem_mem _)).elim (fun h => (hC _ h).le) (by omega)
  have hpos (a : ℕ) (ha : a ∈ Finset.range (3 * q)) :
      1 ≤ (T.filter fun j => a ∈ (sets q C)[j.1]).card := by
    obtain ⟨j, hj, h⟩ := hT a (Finset.mem_range.mp ha)
    exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h⟩⟩
  have h := sum_card_mem T (fun j => (sets q C)[j.1]) (3 * q)
  have h₁ := Finset.sum_le_sum hpos
  have h₂ := Finset.sum_le_sum hle
  have e₁ := Finset.sum_eq_sum_iff_of_le hpos
  have e₂ := Finset.sum_eq_sum_iff_of_le hle
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_range, mul_one, hq] at h₁ h₂ e₁ e₂
  refine ⟨fun a ha => (e₁.mp (by omega) a (Finset.mem_range.mpr ha)).symm, fun j hj => ?_⟩
  refine (mem_sets (List.getElem_mem j.2)).resolve_right fun h' => ?_
  have := e₂.mp (by omega) j hj
  omega

private theorem cover_of_feasible {q : ℕ} {C : List (List ℕ)}
    (hC : ∀ s ∈ C, (row (3 * q) s).length = 3) (h : ExactCoverBy3SetsFeasible (q, C)) :
    q ≤ C.length ∧ ∃ T : Finset (Fin (sets q C).length), T.card = q ∧
      ∀ a < 3 * q, ∃ j ∈ T, a ∈ (sets q C)[j.1] := by
  obtain ⟨sub, hsub, h⟩ := h
  have hC' {s : List ℕ} (hs : s ∈ sub.toFinset) : s ∈ C := hsub.subset (List.mem_toFinset.mp hs)
  have hq : sub.toFinset.card = q := by
    have h₁ := sum_card_mem sub.toFinset (fun s => s) (3 * q)
    have h₂ (a : ℕ) (ha : a ∈ Finset.range (3 * q)) :
        (sub.toFinset.filter fun s => a ∈ s).card = 1 := by
      obtain ⟨s, hs, hu⟩ := h a (Finset.mem_range.mp ha)
      refine Finset.card_eq_one.mpr ⟨s, Finset.ext fun t => ?_⟩
      simpa using ⟨hu t, fun h => h ▸ hs⟩
    rw [Finset.sum_congr rfl h₂, Finset.sum_congr rfl fun s hs => hC s (hC' hs)] at h₁
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h₁
    omega
  obtain ⟨T, -, hinj, hT⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn Set.univ sub.toFinset
    (f := fun j : Fin (sets q C).length => (sets q C)[j.1]) fun s hs => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem
        (show s ∈ sets q C from List.mem_append_left _ (hC' hs))
      exact ⟨⟨j, hj⟩, trivial, rfl⟩
  refine ⟨hq ▸ (List.toFinset_card_le _).trans hsub.length_le, T,
    by rw [← Finset.card_image_of_injOn hinj, hT, hq], fun a ha => ?_⟩
  obtain ⟨s, ⟨hs, has⟩, -⟩ := h a ha
  rw [← List.mem_toFinset, ← hT] at hs
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
  exact ⟨j, hj, has⟩

private theorem feasible_of_cover {q : ℕ} {C : List (List ℕ)}
    (hC : ∀ s ∈ C, (row (3 * q) s).length = 3) (h : ∃ T : Finset (Fin (sets q C).length),
      T.card = q ∧ ∀ a < 3 * q, ∃ j ∈ T, a ∈ (sets q C)[j.1]) :
    ExactCoverBy3SetsFeasible (q, C) := by
  obtain ⟨T, hq, hT⟩ := h
  obtain ⟨h₁, h₂⟩ := once_of_cover hC hq hT
  refine ⟨C.filter fun s => ∃ j ∈ T, (sets q C)[j.1] = s, List.filter_sublist, fun x hx => ?_⟩
  obtain ⟨j, hj, hxj⟩ := hT x hx
  refine ⟨(sets q C)[j.1], ⟨by simpa using ⟨h₂ j hj, j, hj, rfl⟩, hxj⟩, ?_⟩
  rintro s ⟨hs, hxs⟩
  obtain ⟨i, hi, rfl⟩ := of_decide_eq_true (List.mem_filter.mp hs).2
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (h₁ x hx)
  have hik := Finset.mem_singleton.mp (hk ▸ Finset.mem_filter.mpr ⟨hi, hxs⟩)
  have hjk := Finset.mem_singleton.mp (hk ▸ Finset.mem_filter.mpr ⟨hj, hxj⟩)
  rw [hik, hjk]

private theorem wellFormed_iff {q : ℕ} {C : List (List ℕ)} : ExactCoverBy3Sets.WellFormed (q, C) ↔
    ∀ s ∈ C, s.length = 3 ∧ (row (3 * q) s).length = 3 := by
  have hn (s : List ℕ) : (row (3 * q) s).Nodup := List.nodup_range.filter _
  refine forall₂_congr fun s _ => ⟨fun ⟨h, hs, hlt⟩ => ⟨h, ?_⟩, fun ⟨h, hr⟩ => ⟨h, ?_⟩⟩
  · refine Eq.trans ?_ h
    refine ((List.perm_ext_iff_of_nodup (hn s) hs).mpr fun x => ?_).length_eq
    simpa [row] using hlt x
  · have hp := (List.subperm_of_subset (hn s) fun x hx => by
      simpa using (List.mem_filter.mp hx).2).perm_of_length_le (h.trans hr.symm).le
    exact ⟨hp.nodup_iff.mp (hn s), fun x hx =>
      List.mem_range.mp (List.mem_filter.mp (hp.mem_iff.mpr hx)).1⟩

/-! ### The reduction -/

private def target (q : ℕ) (C : List (List ℕ)) : UnitMultiPurposeJobShopInstance :=
  shop ((clockWord q C).flatMap (code (3 * q + 1)))
    ((sets q C).map fun s => (jobWord q s).flatMap (code (3 * q + 1)))

private theorem le_of_mem_jobWord {q : ℕ} {s : List ℕ} : ∀ a ∈ jobWord q s, a ≤ 3 * q := by
  simp only [jobWord, row, List.mem_cons, List.mem_filter, List.mem_range]
  omega

private theorem le_of_mem_clockWord {q : ℕ} {C : List (List ℕ)} :
    ∀ a ∈ clockWord q C, a ≤ 3 * q := by
  simp only [clockWord, List.mem_append, List.mem_flatMap, List.mem_range]
  rintro a (h | h | h | ⟨b, hb, s, -, h⟩)
  · exact (List.eq_of_mem_replicate h).le
  · exact h.le
  · exact (List.eq_of_mem_replicate h).le
  · split_ifs at h
    · exact (List.mem_singleton.mp h).trans_le hb.le
    · exact absurd h List.not_mem_nil

private theorem wellFormed_target (q : ℕ) (C : List (List ℕ)) : WellFormed (target q C) := by
  have hne {l : List ℕ} (h : l ≠ []) : l.flatMap (code (3 * q + 1)) ≠ [] := fun h' => by
    have := le_count_coded (S := 3 * q + 1) h
    simp [h'] at this
  refine wellFormed_shop ⟨hne ?_, mem_coded⟩ fun p hp => ?_
  · simp only [clockWord, sets, ne_eq, List.append_eq_nil_iff, List.replicate_eq_nil_iff,
      List.length_append, List.length_cons, List.length_map, List.length_range]
    omega
  · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨hne (List.cons_ne_nil _ _), mem_coded⟩

private theorem target_feasible_iff {q : ℕ} {C : List (List ℕ)}
    (ht : (target q C).2.1.flatten.length = 2 * (target q C).2.2) :
    UnitMultiprocessorTaskJobShopMakespanFeasible (target q C) ↔
      Merges (clockWord q C) fun j : Fin (sets q C).length => jobWord q (sets q C)[j.1] := by
  rw [target, shop_feasible_iff mem_coded, merges_map_iff]
  · exact merges_coded_iff (Nat.succ_pos _) fun a ha => Nat.lt_succ_of_le (le_of_mem_clockWord a ha)
  · intro p hp
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hp
    exact mem_coded
  · simp only [target, shop, List.flatten_cons, List.length_append, List.length_map] at ht
    omega

-- The number `q` of sets in an exact cover, truncated to the number of all sets.
private def size (i : ExactCoverBy3SetsInstance) : ℕ := min i.1 i.2.length

-- `q` is at most the number of sets, the instance is well formed, and the target has twice as many
-- tasks as time slots before the deadline.
private def valid (i : ExactCoverBy3SetsInstance) : Bool :=
  decide (i.1 < i.2.length + 1) &&
    (decide ((i.2.filter fun s => decide (s.length = 3) &&
      decide ((row (3 * size i) s).length = 3)).length = i.2.length) &&
      decide ((target (size i) i.2).2.1.flatten.length = 2 * (target (size i) i.2).2.2))

private theorem valid_iff {q : ℕ} {C : List (List ℕ)} : valid (q, C) = true ↔ q ≤ C.length ∧
    ExactCoverBy3Sets.WellFormed (q, C) ∧
      (target q C).2.1.flatten.length = 2 * (target q C).2.2 := by
  by_cases hq : q ≤ C.length
  · simp only [valid, size, min_eq_left hq, wellFormed_iff, Bool.and_eq_true, decide_eq_true_eq,
      List.length_filter_eq_length_iff, Nat.lt_succ_iff, hq, true_and]
  · simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Nat.lt_succ_iff, hq, false_and]

private def reduce (i : ExactCoverBy3SetsInstance) : UnitMultiPurposeJobShopInstance :=
  if valid i then target (size i) i.2 else (0, [], 0)

private theorem reduce_correct (i : ExactCoverBy3SetsInstance) :
    (ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3SetsFeasible i) ↔
      (WellFormed (reduce i) ∧ UnitMultiprocessorTaskJobShopMakespanFeasible (reduce i)) := by
  obtain ⟨q, C⟩ := i
  constructor
  · rintro ⟨hw, hf⟩
    have hrow := fun s hs => (wellFormed_iff.mp hw s hs).2
    obtain ⟨hq, T, hT, hcov⟩ := cover_of_feasible hrow hf
    have hm := merges_of_cover hT (once_of_cover hrow hT hcov).1
    have ht : (target q C).2.1.flatten.length = 2 * (target q C).2.2 := by
      have h := (hm.flatMap (code (3 * q + 1))).sum_length
      rw [Fin.sum_univ_fun_getElem (sets q C) fun s =>
        ((jobWord q s).flatMap (code (3 * q + 1))).length] at h
      simp only [target, shop, List.flatten_cons, List.length_append, List.length_map,
        List.length_flatten, List.map_map, Function.comp_def, h]
      omega
    rw [reduce, ite_eq_left (valid_iff.mpr ⟨hq, hw, ht⟩), size, min_eq_left hq]
    exact ⟨wellFormed_target q C, (target_feasible_iff ht).mpr hm⟩
  · rintro ⟨hw, hf⟩
    unfold reduce at hw hf
    split_ifs at hw hf with h
    · obtain ⟨hq, hw, ht⟩ := valid_iff.mp h
      rw [size, min_eq_left hq] at hf
      exact ⟨hw, feasible_of_cover (fun s hs => (wellFormed_iff.mp hw s hs).2)
        (cover_of_merges ((target_feasible_iff ht).mp hf))⟩
    · exact absurd hw.1 (by decide)

/-! ### Polynomial time -/

section
variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

private theorem polyRaw_range {f : α → ℕ} (hf : PolyRaw f) (c : ℕ)
    (hc : ∀ a, f a ≤ c * (bitEncode a).length + c) : PolyRaw fun a => List.range (f a) :=
  .range hf (Polynomial.C c * Polynomial.X + Polynomial.C c) (by simpa using hc)

private theorem polyRaw_replicate {f : α → ℕ} {g : α → δ} (hf : PolyRaw f) (c : ℕ)
    (hc : ∀ a, f a ≤ c * (bitEncode a).length + c) (hg : PolyRaw g) :
    PolyRaw fun a => List.replicate (f a) (g a) :=
  (PolyRaw.listMap (f := fun a _ => g a) (polyRaw_range hf c hc) (PolyRaw.fst.comp hg)).congr
    fun a => by simp [List.map_const']

private theorem polyRaw_coded {M : α → ℕ} {w : α → List ℕ} (hM : PolyRaw M)
    (hc : ∀ a, M a ≤ 3 * (bitEncode a).length) (hw : PolyRaw w) (hle : ∀ a, ∀ x ∈ w a, x ≤ M a) :
    PolyRaw fun a => (w a).flatMap (code (M a + 1)) := by
  have hM' : PolyRaw fun p : α × ℕ => M p.1 := PolyRaw.fst.comp hM
  have hk : PolyRaw fun p : α × ℕ => M p.1 + 1 + min p.2 (M p.1) :=
    ((hM'.comp .succ).natAdd (.ite ((PolyRaw.snd.pair hM').comp .natLt) .snd hM')).congr
      fun p => by simp only [decide_eq_true_eq]; split_ifs <;> omega
  have hc' (p : α × ℕ) : M p.1 + 1 + min p.2 (M p.1) ≤ 6 * (bitEncode p).length + 6 := by
    have h := hc p.1
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  have hcode : PolyRaw fun p : α × ℕ => code (M p.1 + 1) (min p.2 (M p.1)) :=
    (polyRaw_replicate hk 6 hc' (.const [1])).append (polyRaw_replicate hk 6 hc' (.const [2]))
  exact (PolyRaw.listFlatMap (f := fun a x => code (M a + 1) (min x (M a))) hw hcode).congr
    fun a => List.flatMap_congr fun x hx => by rw [min_eq_left (hle a x hx)]
end

private theorem length_le_encode (i : ExactCoverBy3SetsInstance) :
    i.2.length ≤ (bitEncode i).length := by
  rw [PolyRaw.encode_prod, List.length_append]
  exact (PolyRaw.length_le_encode_list i.2).trans (Nat.le_add_left _ _)

private theorem size_le_encode (i : ExactCoverBy3SetsInstance) : size i ≤ (bitEncode i).length :=
  (min_le_right _ _).trans (length_le_encode i)

private theorem polyRaw_size : PolyRaw size :=
  (PolyRaw.ite (.comp (.pair .fst (.comp .snd .length)) .natLt) .fst (.comp .snd .length)).congr
    fun i => by simp only [decide_eq_true_eq, size]; split_ifs <;> omega

private theorem polyRaw_top : PolyRaw fun i : ExactCoverBy3SetsInstance => 3 * size i :=
  (PolyRaw.const 3).natMul polyRaw_size

private theorem polyRaw_universe :
    PolyRaw fun i : ExactCoverBy3SetsInstance => List.range (3 * size i) :=
  polyRaw_range polyRaw_top 3 fun i => by have := size_le_encode i; omega

private theorem polyRaw_row :
    PolyRaw fun p : ExactCoverBy3SetsInstance × List ℕ => row (3 * size p.1) p.2 :=
  PolyRaw.filter_comp (p := fun p a => decide (a ∈ p.2)) (PolyRaw.fst.comp polyRaw_universe)
    (PolyRaw.decide_mem .snd (PolyRaw.fst.comp .snd))

private theorem polyRaw_sets : PolyRaw fun i : ExactCoverBy3SetsInstance => sets (size i) i.2 :=
  .append .snd (.cons .nil (.listMap (f := fun _ a => [a]) polyRaw_universe (.singleton .snd)))

private theorem polyRaw_clockWord :
    PolyRaw fun i : ExactCoverBy3SetsInstance => clockWord (size i) i.2 := by
  have hrest (i : ExactCoverBy3SetsInstance) :
      (sets (size i) i.2).length - size i ≤ 4 * (bitEncode i).length + 4 := by
    have h₁ := size_le_encode i
    have h₂ := length_le_encode i
    simp only [sets, List.length_append, List.length_cons, List.length_map, List.length_range]
    omega
  have hmem : PolyRaw fun p : (ExactCoverBy3SetsInstance × ℕ) × List ℕ =>
      if p.1.2 ∈ p.2 then [p.1.2] else [] :=
    (PolyRaw.ite (PolyRaw.decide_mem (PolyRaw.fst.comp .snd) .snd)
      (.singleton (PolyRaw.fst.comp .snd)) .nil).congr fun p => by simp
  exact (polyRaw_replicate polyRaw_size 1 (fun i => by have := size_le_encode i; omega)
    polyRaw_top).append (polyRaw_universe.append
      ((polyRaw_replicate ((polyRaw_sets.comp .length).natSub polyRaw_size) 4 hrest
        polyRaw_top).append
          (.listFlatMap polyRaw_universe (.listFlatMap (PolyRaw.fst.comp .snd) hmem))))

private theorem polyRaw_target :
    PolyRaw fun i : ExactCoverBy3SetsInstance => target (size i) i.2 := by
  have hbound (i : ExactCoverBy3SetsInstance) : 3 * size i ≤ 3 * (bitEncode i).length :=
    Nat.mul_le_mul_left 3 (size_le_encode i)
  have hclock := polyRaw_coded polyRaw_top hbound polyRaw_clockWord fun i => le_of_mem_clockWord
  have hjobs := PolyRaw.listMap (f := fun i s =>
    (jobWord (size i) s).flatMap (code (3 * size i + 1))) polyRaw_sets
      (polyRaw_coded (PolyRaw.fst.comp polyRaw_top) (fun p => by
        have := hbound p.1
        rw [PolyRaw.encode_prod, List.length_append, length_delimit]
        omega) (.cons (PolyRaw.fst.comp polyRaw_top) polyRaw_row) fun p => le_of_mem_jobWord)
  have hother : PolyRaw fun p : ExactCoverBy3SetsInstance × List ℕ => other p.2 :=
    .listMap (f := fun _ x => 3 - x) .snd ((PolyRaw.const 3).natSub .snd)
  exact .pair (.const 2) (.pair (.cons (.listMap hclock hother) hjobs) (hclock.comp .length))

private theorem polyRaw_reduce : PolyRaw reduce := by
  have hset : PolyRaw fun p : ExactCoverBy3SetsInstance × List ℕ =>
      decide (p.2.length = 3) && decide ((row (3 * size p.1) p.2).length = 3) :=
    .boolOp (· && ·) (((PolyRaw.snd.comp .length).pair (.const 3)).comp .natEq)
      (((polyRaw_row.comp .length).pair (.const 3)).comp .natEq)
  have hsets := (PolyRaw.filter_comp (p := fun i s => decide (s.length = 3) &&
    decide ((row (3 * size i) s).length = 3)) .snd hset).comp .length
  have hvalid : PolyRaw valid :=
    .boolOp (· && ·) ((PolyRaw.fst.pair ((PolyRaw.snd.comp .length).comp .succ)).comp .natLt)
      (.boolOp (· && ·) ((hsets.pair (PolyRaw.snd.comp .length)).comp .natEq)
        ((((((polyRaw_target.comp .snd).comp .fst).comp .flatten).comp .length).pair
          ((PolyRaw.const 2).natMul ((polyRaw_target.comp .snd).comp .snd))).comp .natEq))
  exact .ite hvalid polyRaw_target (.const _)

/-- **SAT reduces to MULTIPROCESSOR-TASK JOB SHOP `JMPT2|p_ij=1|C_max`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker (2007), Section 11.2; Brucker and Krämer (1995);
Brucker and Knust, scheduling classification, class `mpt_shop`. -/
public theorem satDec_polyManyOneRed_unitMultiprocessorTaskJobShopMakespan :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitMultiprocessorTaskJobShopMakespanDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets
    ⟨fun x => bitEncode ((bitDecode (α := ExactCoverBy3SetsInstance) x).elim (0, [], 0) reduce),
      (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat
        (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
        (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
          (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat)))
        polyRaw_reduce (0, [], 0)).comp
        KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := ExactCoverBy3SetsInstance) x with
  | none =>
    simp [ExactCoverBy3Sets.exactCoverBy3SetsDec, unitMultiprocessorTaskJobShopMakespanDec, hx,
      bitDecode_bitEncode, WellFormed]
  | some i =>
    simp only [ExactCoverBy3Sets.exactCoverBy3SetsDec, unitMultiprocessorTaskJobShopMakespanDec,
      hx, Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (reduce_correct i)

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespan
