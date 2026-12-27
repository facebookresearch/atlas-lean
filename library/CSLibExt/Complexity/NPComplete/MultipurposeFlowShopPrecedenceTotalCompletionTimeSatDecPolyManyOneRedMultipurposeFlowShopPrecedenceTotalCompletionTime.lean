/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTimeDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# SAT reduces to a unit-time flow shop with precedence and total completion time

The reduction maps CLIQUE to a single stage. With three jobs per machine on average,
the total completion time bound forces three full batches of unit jobs.
The vertex jobs in the first batch select a set of vertices, and edge jobs in the
second batch require both of their endpoints to belong to that set.
The polynomial-time map writes the canonical encoding of the shop and its precedence relation.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTime

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed PrecedenceWellFormed
  IsPrecedenceSchedule IsMPMFlowShopSchedule Prec completionTime)
open MetaMathlibExt.BitstringEncoding
open scoped BigOperators

variable {J : Type*}

private def batch [Fintype J] [DecidableEq J] (t : J → ℕ) (s : ℕ) : Finset J :=
  Finset.univ.filter fun j => t j = s

private theorem mem_batch [Fintype J] [DecidableEq J] (t : J → ℕ) (s : ℕ) (j : J) :
    j ∈ batch t s ↔ t j = s := by
  simp [batch]

private theorem count_batch [Fintype J] [DecidableEq J] (t : J → ℕ) (s : ℕ) :
    ∑ j, (if t j = s then 1 else 0) = (batch t s).card := by
  rw [← Finset.sum_filter]
  simp [batch]

private theorem batch_capacity [Fintype J] [DecidableEq J] {m : ℕ} {t : J → ℕ}
    {a : J → Fin m} (h : Function.Injective fun j => (t j, a j)) (s : ℕ) :
    (batch t s).card ≤ m := by
  have ha : Set.InjOn a (↑(batch t s)) := by
    intro i hi j hj he
    apply h
    exact Prod.ext ((mem_batch t s i).mp hi |>.trans ((mem_batch t s j).mp hj).symm) he
  rw [← Finset.card_image_of_injOn ha]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

private theorem batch_machines [Fintype J] [DecidableEq J] {m : ℕ} (t : J → ℕ)
    (h : ∀ s, (batch t s).card ≤ m) :
    ∃ a : J → Fin m, Function.Injective fun j => (t j, a j) := by
  let e (s : ℕ) := Finset.equivFinOfCardEq (s := batch t s) rfl
  let a (j : J) : Fin m := Fin.castLE (h (t j)) (e (t j) ⟨j, (mem_batch t _ _).mpr rfl⟩)
  refine ⟨a, fun i j he => ?_⟩
  have ht : t i = t j := congrArg Prod.fst he
  have ha : (a i : ℕ) = a j := congrArg (fun p : ℕ × Fin m => (p.2 : ℕ)) he
  have eq_of_rank (s u : ℕ) (hs : s = u) (v : batch t s) (w : batch t u)
      (hvw : (e s v : ℕ) = (e u w : ℕ)) : v.val = w.val := by
    subst u
    exact congrArg Subtype.val ((e s).injective (Fin.ext hvw))
  exact eq_of_rank (t i) (t j) ht ⟨i, (mem_batch t _ _).mpr rfl⟩
    ⟨j, (mem_batch t _ _).mpr rfl⟩ ha

private theorem three_batches [Fintype J] [DecidableEq J] {m : ℕ}
    (hc : Fintype.card J = 3 * m) (t : J → ℕ) (hcap : ∀ s, (batch t s).card ≤ m)
    (hcost : ∑ j, (t j + 1) ≤ 6 * m) :
    (∀ j, t j ≤ 2) ∧ (batch t 0).card = m ∧ (batch t 1).card = m := by
  have pointwise (j : J) : t j + 1 + (if t j = 0 then 1 else 0) +
      (if t j = 0 then 1 else 0) + (if t j = 1 then 1 else 0) = 3 + (t j - 2) := by
    split_ifs <;> omega
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset J) = _) (fun j _ => pointwise j)
  simp only [Finset.sum_add_distrib, count_batch, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, hc] at h
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, hc] at hcost
  have h0 := hcap 0
  have h1 := hcap 1
  refine ⟨fun j => ?_, by omega, by omega⟩
  have hj := Finset.single_le_sum (f := fun j => t j - 2) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
  omega

private def machines (n e k q : ℕ) := n + e + k + q + 1
private def early (n e q : ℕ) := n + e + q + 1
private def middle (e k : ℕ) := e + 2 * k + 1
private def late (n k q : ℕ) := n + k + 2 * q + 1

private abbrev GadgetJob (n e k q : ℕ) :=
  Fin n ⊕ Fin e ⊕ Fin (early n e q) ⊕ Fin (middle e k) ⊕ Fin (late n k q)

private abbrev vertex {n e k q : ℕ} (i : Fin n) : GadgetJob n e k q := .inl i
private abbrev edgeJob {n e k q : ℕ} (i : Fin e) : GadgetJob n e k q := .inr (.inl i)
private abbrev firstJob {n e k q : ℕ} (i : Fin (early n e q)) : GadgetJob n e k q :=
  .inr (.inr (.inl i))
private abbrev secondJob {n e k q : ℕ} (i : Fin (middle e k)) : GadgetJob n e k q :=
  .inr (.inr (.inr (.inl i)))
private abbrev thirdJob {n e k q : ℕ} (i : Fin (late n k q)) : GadgetJob n e k q :=
  .inr (.inr (.inr (.inr i)))

private inductive Before {n e k q : ℕ} (ends : Fin e → Fin n × Fin n) :
    GadgetJob n e k q → GadgetJob n e k q → Prop
  | left (i : Fin e) : Before ends (vertex (ends i).1) (edgeJob i)
  | right (i : Fin e) : Before ends (vertex (ends i).2) (edgeJob i)
  | firstSecond (i : Fin (early n e q)) (j : Fin (middle e k)) :
    Before ends (firstJob i) (secondJob j)
  | firstThird (i : Fin (early n e q)) (j : Fin (late n k q)) :
    Before ends (firstJob i) (thirdJob j)
  | secondThird (i : Fin (middle e k)) (j : Fin (late n k q)) :
    Before ends (secondJob i) (thirdJob j)

private theorem before_irrefl {n e k q : ℕ} (ends : Fin e → Fin n × Fin n) :
    ∀ j : GadgetJob n e k q, ¬ Before ends j j := by
  intro j h
  rcases j with i | (i | (i | (i | i))) <;> cases h

private theorem before_trans {n e k q : ℕ} {ends : Fin e → Fin n × Fin n}
    {i j l : GadgetJob n e k q} (h : Before ends i j) (h' : Before ends j l) :
    Before ends i l := by
  cases h <;> cases h'
  exact .firstThird _ _

private abbrev jobCount (n e k q : ℕ) :=
  n + (e + (early n e q + (middle e k + late n k q)))

private def numbering (n e k q : ℕ) : GadgetJob n e k q ≃ Fin (jobCount n e k q) :=
  (Equiv.sumCongr (Equiv.refl _) <|
    (Equiv.sumCongr (Equiv.refl _) <|
      (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
      finSumFinEquiv).trans finSumFinEquiv

private theorem card_gadget (n e k q : ℕ) :
    Fintype.card (GadgetJob n e k q) = 3 * machines n e k q := by
  rw [Fintype.card_congr (numbering n e k q), Fintype.card_fin]
  unfold jobCount machines early middle late
  omega

private theorem card_batch_gadget {n e k q : ℕ} (t : GadgetJob n e k q → ℕ) (s : ℕ) :
    (batch t s).card =
      (batch (t ∘ vertex) s).card + (batch (t ∘ edgeJob) s).card +
        (batch (t ∘ firstJob) s).card + (batch (t ∘ secondJob) s).card +
        (batch (t ∘ thirdJob) s).card := by
  simp only [← count_batch, GadgetJob, Fintype.sum_sum_type, Function.comp_apply,
    vertex, edgeJob, firstJob, secondJob, thirdJob]
  omega

private theorem batch_full [Fintype J] [DecidableEq J] (t : J → ℕ) (s : ℕ)
    (h : ∀ j, t j = s) : (batch t s).card = Fintype.card J := by
  simp [batch, h]

private theorem batch_empty [Fintype J] [DecidableEq J] (t : J → ℕ) (s : ℕ)
    (h : ∀ j, t j ≠ s) : (batch t s).card = 0 := by
  simp [batch, h]

open Classical in
private theorem schedule_gadget_iff {n e k q : ℕ} (ends : Fin e → Fin n × Fin n) :
    (∃ (t : GadgetJob n e k q → ℕ) (a : GadgetJob n e k q → Fin (machines n e k q)),
      Function.Injective (fun j => (t j, a j)) ∧
      (∀ i j, Before ends i j → t i < t j) ∧
      ∑ j, (t j + 1) ≤ 6 * machines n e k q) ↔
    ∃ (S : Finset (Fin n)) (E : Finset (Fin e)), S.card = k ∧ E.card = q ∧
      ∀ i ∈ E, (ends i).1 ∈ S ∧ (ends i).2 ∈ S := by
  constructor
  · rintro ⟨t, a, hinj, hp, hsum⟩
    obtain ⟨ht, ht0, ht1⟩ := three_batches (card_gadget n e k q) t
      (batch_capacity hinj) hsum
    have hchain (i : Fin (early n e q)) (j : Fin (middle e k)) (l : Fin (late n k q)) :
        t (firstJob i) = 0 ∧ t (secondJob j) = 1 ∧ t (thirdJob l) = 2 := by
      have ha := hp _ _ (Before.firstSecond i j)
      have hb := hp _ _ (Before.secondThird j l)
      have hc := ht (thirdJob l)
      omega
    let i₀ : Fin (early n e q) := ⟨0, by unfold early; omega⟩
    let j₀ : Fin (middle e k) := ⟨0, by unfold middle; omega⟩
    let l₀ : Fin (late n k q) := ⟨0, by unfold late; omega⟩
    have hFirst (i) := (hchain i j₀ l₀).1
    have hSecond (j) := (hchain i₀ j l₀).2.1
    have hThird (l) := (hchain i₀ j₀ l).2.2
    have hEdge (i : Fin e) : t (edgeJob i) ≠ 0 := by
      have := hp _ _ (Before.left i)
      omega
    let S := batch (t ∘ vertex) 0
    have hS : S.card = k := by
      rw [card_batch_gadget, batch_full (t ∘ firstJob) 0 hFirst, Fintype.card_fin,
        batch_empty (t ∘ edgeJob) 0 hEdge,
        batch_empty (t ∘ secondJob) 0 (fun j => by simp [Function.comp_apply, hSecond j]),
        batch_empty (t ∘ thirdJob) 0 (fun l => by simp [Function.comp_apply, hThird l])] at ht0
      dsimp only [S]
      unfold early machines at ht0
      omega
    let E := batch (t ∘ edgeJob) 1
    have hV : (batch (t ∘ vertex) 1).card + S.card ≤ n := by
      have hd : Disjoint (batch (t ∘ vertex) 1) S := by
        rw [Finset.disjoint_left]
        intro j hj h
        have h0 := (mem_batch _ _ _).mp h
        have h1 := (mem_batch _ _ _).mp hj
        omega
      rw [← Finset.card_union_of_disjoint hd]
      simpa using Finset.card_le_univ (batch (t ∘ vertex) 1 ∪ S)
    have hE : q ≤ E.card := by
      rw [card_batch_gadget, batch_empty (t ∘ firstJob) 1
          (fun i => by simp [Function.comp_apply, hFirst i]),
        batch_full (t ∘ secondJob) 1 hSecond, Fintype.card_fin,
        batch_empty (t ∘ thirdJob) 1 (fun l => by simp [Function.comp_apply, hThird l])] at ht1
      unfold middle machines at ht1
      dsimp only [E]
      omega
    obtain ⟨E', hsub, hcard⟩ := Finset.exists_subset_card_eq hE
    refine ⟨S, E', hS, hcard, fun i hi => ?_⟩
    have he := (mem_batch _ _ _).mp (hsub hi)
    have hl := hp _ _ (Before.left i)
    have hr := hp _ _ (Before.right i)
    change t (edgeJob i) = 1 at he
    exact ⟨(mem_batch _ _ _).mpr (by dsimp; omega), (mem_batch _ _ _).mpr (by dsimp; omega)⟩
  · rintro ⟨S, E, hS, hE, hends⟩
    let t : GadgetJob n e k q → ℕ :=
      Sum.elim (fun v => if v ∈ S then 0 else 1) <|
        Sum.elim (fun i => if i ∈ E then 1 else 2) <|
          Sum.elim (fun _ => 0) <| Sum.elim (fun _ => 1) (fun _ => 2)
    have hv (s : ℕ) : batch (t ∘ vertex) s = if s = 0 then S else if s = 1 then Sᶜ else ∅ := by
      ext i
      rw [mem_batch]
      change (if i ∈ S then 0 else 1) = s ↔ _
      by_cases hi : i ∈ S <;> rcases s with _ | _ | s <;> simp [hi]
    have he (s : ℕ) : batch (t ∘ edgeJob) s =
        if s = 1 then E else if s = 2 then Eᶜ else ∅ := by
      ext i
      rw [mem_batch]
      change (if i ∈ E then 1 else 2) = s ↔ _
      by_cases hi : i ∈ E <;> rcases s with _ | _ | _ | s <;> simp [hi]
    have hcard (s : ℕ) : (batch t s).card =
        (if s = 0 then k + early n e q else 0) +
        (if s = 1 then n - k + q + middle e k else 0) +
        (if s = 2 then e - q + late n k q else 0) := by
      rw [card_batch_gadget, hv, he]
      change _ + _ + (batch (fun _ : Fin (early n e q) => 0) s).card +
        (batch (fun _ : Fin (middle e k) => 1) s).card +
        (batch (fun _ : Fin (late n k q) => 2) s).card = _
      rcases s with _ | _ | _ | s <;> simp [batch, hS, hE, Finset.card_compl]
    have hkn : k ≤ n := by simpa [hS] using Finset.card_le_univ S
    have hqe : q ≤ e := by simpa [hE] using Finset.card_le_univ E
    have hzero : (batch t 0).card = machines n e k q := by
      simp [hcard, machines, early]
      omega
    have hone : (batch t 1).card = machines n e k q := by
      simp [hcard, machines, middle]
      omega
    have htwo : (batch t 2).card = machines n e k q := by
      simp [hcard, machines, late]
      omega
    have hcap (s : ℕ) : (batch t s).card ≤ machines n e k q := by
      rcases s with _ | _ | _ | s
      · exact hzero.le
      · exact hone.le
      · exact htwo.le
      · simp [hcard]
    obtain ⟨a, ha⟩ := batch_machines t hcap
    refine ⟨t, a, ha, ?_, ?_⟩
    · intro i j h
      cases h with
      | left i =>
        by_cases hi : i ∈ E
        · simp [t, hi, (hends i hi).1]
        · by_cases hv : (ends i).1 ∈ S <;> simp [t, hi, hv]
      | right i =>
        by_cases hi : i ∈ E
        · simp [t, hi, (hends i hi).2]
        · by_cases hv : (ends i).2 ∈ S <;> simp [t, hi, hv]
      | firstSecond => exact Nat.zero_lt_succ 0
      | firstThird => exact Nat.zero_lt_succ 1
      | secondThird => exact Nat.lt_succ_self 1
    · have heq (j : GadgetJob n e k q) : t j + 1 =
          (if t j = 0 then 1 else 0) + (if t j = 1 then 2 else 0) +
            (if t j = 2 then 3 else 0) := by
        have hle : t j ≤ 2 := by
          rcases j with j | (j | (j | (j | j))) <;> simp [t] <;> split <;> omega
        split_ifs <;> omega
      have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (GadgetJob n e k q)) = _)
        (fun j _ => heq j)
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
        smul_eq_mul] at hsum
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      change _ = (batch t 0).card * 1 + (batch t 1).card * 2 +
        (batch t 2).card * 3 at hsum
      omega

private def firstIndex (n e : ℕ) := n + e
private def secondIndex (n e q : ℕ) := firstIndex n e + early n e q
private def thirdIndex (n e k q : ℕ) := secondIndex n e q + middle e k

private def cross (s r t u : ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap fun i => (List.range u).map fun j => (s + i, t + j)

private def precedence (n : ℕ) (es : List (ℕ × ℕ)) (k q : ℕ) : List (ℕ × ℕ) :=
  let e := es.length
  ((((List.range e).flatMap fun i =>
    let p := es.getD i (0, 0)
    [(p.1, n + i), (p.2, n + i)]) ++
  cross (firstIndex n e) (early n e q) (secondIndex n e q) (middle e k)) ++
  cross (firstIndex n e) (early n e q) (thirdIndex n e k q) (late n k q)) ++
  cross (secondIndex n e q) (middle e k) (thirdIndex n e k q) (late n k q)

private abbrev layout (n : ℕ) (es : List (ℕ × ℕ)) (k q : ℕ) :
    MultipurposeFlowShopPrecedenceTotalCompletionTimeInstance :=
  let e := es.length
  let m := machines n e k q
  (m, [List.range m], List.replicate (jobCount n e k q) [1], precedence n es k q, 6 * m)

private def endpoints {n : ℕ} (es : List (ℕ × ℕ))
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n) (i : Fin es.length) : Fin n × Fin n :=
  (⟨es[i].1, (hb _ (List.getElem_mem i.isLt)).1⟩, ⟨es[i].2, (hb _ (List.getElem_mem i.isLt)).2⟩)

private theorem number_vertex {n e k q : ℕ} (v : Fin n) :
    (numbering n e k q (vertex v)).val = v.val := rfl

private theorem number_edge {n e k q : ℕ} (i : Fin e) :
    (numbering n e k q (edgeJob i)).val = n + i.val := rfl

private theorem number_first {n e k q : ℕ} (i : Fin (early n e q)) :
    (numbering n e k q (firstJob i)).val = firstIndex n e + i.val := by
  change n + (e + i.val) = _
  simp [firstIndex, Nat.add_assoc]

private theorem number_second {n e k q : ℕ} (i : Fin (middle e k)) :
    (numbering n e k q (secondJob i)).val = secondIndex n e q + i.val := by
  change n + (e + (early n e q + i.val)) = _
  simp [secondIndex, firstIndex, Nat.add_assoc]

private theorem number_third {n e k q : ℕ} (i : Fin (late n k q)) :
    (numbering n e k q (thirdJob i)).val = thirdIndex n e k q + i.val := by
  change n + (e + (early n e q + (middle e k + i.val))) = _
  simp [thirdIndex, secondIndex, firstIndex, Nat.add_assoc]

private theorem mem_cross {s r t u x y : ℕ} :
    (x, y) ∈ cross s r t u ↔ ∃ i < r, ∃ j < u, x = s + i ∧ y = t + j := by
  simp only [cross, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨i, hi, j, hj, hx, hy⟩ => ⟨i, hi, j, hj, hx.symm, hy.symm⟩,
    fun ⟨i, hi, j, hj, hx, hy⟩ => ⟨i, hi, j, hj, hx.symm, hy.symm⟩⟩

private theorem number_arcs {n k q : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n) (x y : ℕ) :
    (x, y) ∈ precedence n es k q ↔
      ∃ i j, Before (k := k) (q := q) (endpoints es hb) i j ∧
        (numbering n es.length k q i).val = x ∧ (numbering n es.length k q j).val = y := by
  simp only [precedence, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq, mem_cross]
  constructor
  · rintro (((⟨i, hi, he⟩ | ⟨i, hi, j, hj, rfl, rfl⟩) |
      ⟨i, hi, j, hj, rfl, rfl⟩) | ⟨i, hi, j, hj, rfl, rfl⟩)
    · rw [List.getD_eq_getElem _ _ hi] at he
      rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨_, _, Before.left ⟨i, hi⟩, hx.symm, hy.symm⟩
      · exact ⟨_, _, Before.right ⟨i, hi⟩, hx.symm, hy.symm⟩
    · exact ⟨_, _, Before.firstSecond ⟨i, hi⟩ ⟨j, hj⟩, number_first _, number_second _⟩
    · exact ⟨_, _, Before.firstThird ⟨i, hi⟩ ⟨j, hj⟩, number_first _, number_third _⟩
    · exact ⟨_, _, Before.secondThird ⟨i, hi⟩ ⟨j, hj⟩, number_second _, number_third _⟩
  · rintro ⟨i, j, h, rfl, rfl⟩
    cases h with
    | left i =>
      exact .inl (.inl (.inl ⟨i.val, i.isLt,
        .inl ⟨by simp [endpoints, i.isLt, number_vertex], rfl⟩⟩))
    | right i =>
      exact .inl (.inl (.inl ⟨i.val, i.isLt,
        .inr ⟨by simp [endpoints, i.isLt, number_vertex], rfl⟩⟩))
    | firstSecond i j =>
      exact .inl (.inl (.inr ⟨i.val, i.isLt, j.val, j.isLt, number_first _, number_second _⟩))
    | firstThird i j =>
      exact .inl (.inr ⟨i.val, i.isLt, j.val, j.isLt, number_first _, number_third _⟩)
    | secondThird i j =>
      exact .inr ⟨i.val, i.isLt, j.val, j.isLt, number_second _, number_third _⟩

private def jobEquiv (n : ℕ) (es : List (ℕ × ℕ)) (k q : ℕ) :
    GadgetJob n es.length k q ≃ Job (layout n es k q) :=
  (numbering n es.length k q).trans (finCongr (List.length_replicate ..).symm)

private theorem numbered_prec {n k q : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n) (i j : GadgetJob n es.length k q) :
    Prec (precedence n es k q) (jobEquiv n es k q i) (jobEquiv n es k q j) ↔
      Before (endpoints es hb) i j := by
  unfold Prec
  rw [number_arcs hb]
  constructor
  · rintro ⟨a, b, h, ha, hb'⟩
    have ha' : a = i := (numbering n es.length k q).injective (Fin.ext ha)
    have hb'' : b = j := (numbering n es.length k q).injective (Fin.ext hb')
    simpa [ha', hb''] using h
  · exact fun h => ⟨i, j, h, rfl, rfl⟩

private theorem layout_wellFormed {n k q : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n) : WellFormed (layout n es k q) := by
  let f := jobEquiv n es k q
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · simp [StagesWellFormed]
  · simp [machines]
  · simp
  · rintro ⟨x, y⟩ h
    obtain ⟨i, j, -, rfl, rfl⟩ := (number_arcs hb x y).mp h
    simpa only [layout, List.length_replicate] using
      ⟨(numbering n es.length k q i).isLt, (numbering n es.length k q j).isLt⟩
  · refine { irrefl := ?_, trans := ?_ }
    · intro x
      obtain ⟨i, rfl⟩ := f.surjective x
      exact fun h => before_irrefl _ i ((numbered_prec hb i i).mp h)
    · intro x y z
      obtain ⟨i, rfl⟩ := f.surjective x
      obtain ⟨j, rfl⟩ := f.surjective y
      obtain ⟨l, rfl⟩ := f.surjective z
      exact fun h h' => (numbered_prec hb i l).mpr
        (before_trans ((numbered_prec hb i j).mp h) ((numbered_prec hb j l).mp h'))

private theorem one_stage {n : ℕ} (σ : Fin n → Fin 1 → ℕ) (j : Fin n) :
    completionTime (fun _ _ => 1) σ j = σ j 0 + 1 := by
  simp [completionTime, Finset.univ_unique]

private theorem layout_schedule {n k q : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n) :
    MultipurposeFlowShopPrecedenceTotalCompletionTimeFeasible (layout n es k q) ↔
    ∃ (S : Finset (Fin n)) (E : Finset (Fin es.length)), S.card = k ∧ E.card = q ∧
      ∀ i ∈ E, (endpoints es hb i).1 ∈ S ∧ (endpoints es hb i).2 ∈ S := by
  rw [← schedule_gadget_iff (endpoints es hb)]
  let f := jobEquiv n es k q
  constructor
  · rintro ⟨σ, a, ⟨⟨-, -, hdis⟩, hp⟩, hsum⟩
    refine ⟨fun j => σ (f j) 0, fun j => a (f j) 0, ?_, ?_, ?_⟩
    · intro i j h
      by_contra hne
      have hd := hdis (f i) 0 (f j) 0 (fun he => hne (f.injective (congrArg Prod.fst he)))
        (congrArg Prod.snd h)
      have ht := congrArg Prod.fst h
      change σ (f i) 0 = σ (f j) 0 at ht
      exact (Finset.disjoint_left.mp hd) (a := σ (f i) 0)
        (by simp) (by rw [ht]; simp)
    · intro i j h
      have hp' := hp (f i) (f j) ((numbered_prec hb i j).mpr h) 0
      change @completionTime _ 1 (fun _ _ => 1) σ (f i) ≤ _ at hp'
      rw [one_stage σ (f i)] at hp'
      exact hp'
    · rw [f.sum_comp (fun j => σ j 0 + 1)]
      change (∑ j : Job (layout n es k q), @completionTime _ 1 (fun _ _ => 1) σ j) ≤ _
        at hsum
      simpa only [one_stage σ] using hsum
  · rintro ⟨t, a, ha, hp, hsum⟩
    let τ : Job (layout n es k q) → Fin 1 → ℕ := fun j _ => t (f.symm j)
    refine ⟨τ, fun j _ => a (f.symm j), ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro j s
      have hs : s = 0 := @Subsingleton.elim (Fin 1) inferInstance s 0
      subst s
      exact List.mem_range.mpr (a _).isLt
    · intro j s h
      change s.val + 1 < 1 at h
      omega
    · intro i s j u hn hm
      have hs : s = u := @Subsingleton.elim (Fin 1) inferInstance s u
      subst u
      refine Finset.disjoint_left.mpr fun b hb₁ hb₂ => ?_
      change b ∈ Finset.Ico (t (f.symm i)) (t (f.symm i) + 1) at hb₁
      change b ∈ Finset.Ico (t (f.symm j)) (t (f.symm j) + 1) at hb₂
      simp only [Finset.mem_Ico] at hb₁ hb₂
      have ht : t (f.symm i) = t (f.symm j) := by omega
      have hij := f.symm.injective (ha (Prod.ext ht hm))
      exact hn (by rw [hij])
    · intro i j h s
      have h' : Prec (precedence n es k q) (f (f.symm i)) (f (f.symm j)) := by
        simpa only [Equiv.apply_symm_apply] using h
      have hp' := hp (f.symm i) (f.symm j) ((numbered_prec hb _ _).mp h')
      change @completionTime _ 1 (fun _ _ => 1) τ i ≤ _
      rw [one_stage τ i]
      exact hp'
    · change (∑ j : Job (layout n es k q), @completionTime _ 1 (fun _ _ => 1) τ j) ≤ _
      simp only [one_stage τ]
      change ∑ j, (t (f.symm j) + 1) ≤ _
      rw [f.symm.sum_comp (fun j => t j + 1)]
      exact hsum

private theorem chosen_edges_iff {n k q : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ p ∈ es, p.1 < n ∧ p.2 < n) :
    (∃ (S : Finset (Fin n)) (E : Finset (Fin es.length)), S.card = k ∧ E.card = q ∧
      ∀ i ∈ E, (endpoints es hb i).1 ∈ S ∧ (endpoints es hb i).2 ∈ S) ↔
    DensestKSubgraph.DensestKSubgraphFeasible (n, es, k, q) := by
  classical
  let indices := List.finRange es.length
  have hall : indices.map es.get = es := by
    exact List.map_get_finRange es
  have hnd : indices.Nodup := List.nodup_finRange _
  have hmem (i : Fin es.length) : i ∈ indices := List.mem_finRange _
  constructor
  · rintro ⟨S, E, hS, hE, hend⟩
    let es' := indices.filter (· ∈ E)
    have hf : es'.toFinset = E := by
      ext i
      simp [es', hmem]
    refine ⟨S.image Fin.val, ?_, ?_, es'.map es.get, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      exact i.isLt
    · rwa [Finset.card_image_of_injective _ Fin.val_injective]
    · have hsub : es'.Sublist indices := List.filter_sublist
      have hmap := hsub.map es.get
      rw [hall] at hmap
      exact hmap
    · have hcard := List.toFinset_card_of_nodup (hnd.filter (fun i => decide (i ∈ E)))
      change es'.toFinset.card = es'.length at hcard
      rw [hf, hE] at hcard
      simpa only [List.length_map] using hcard.le
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      have he : i ∈ E := by simpa [← hf] using List.mem_toFinset.mpr hi
      exact ⟨Finset.mem_image_of_mem _ (hend i he).1, Finset.mem_image_of_mem _ (hend i he).2⟩
  · rintro ⟨S, hbS, hS, es', hsub, hq, hend⟩
    let V : Finset (Fin n) := Finset.univ.filter fun i => i.val ∈ S
    have hV : V.image Fin.val = S := by
      ext j
      simp only [Finset.mem_image, V, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hj => ⟨⟨j, hbS j hj⟩, hj, rfl⟩⟩
    let ok (p : ℕ × ℕ) : Bool := p.1 ∈ S && p.2 ∈ S
    let good := indices.filter fun i => ok (es.get i)
    have hgood : good.map es.get = es.filter ok := calc
      good.map es.get = (indices.map es.get).filter ok := by
        rw [List.filter_map]
        rfl
      _ = es.filter ok := congrArg (List.filter ok) hall
    have hfiltered : es'.filter ok = es' := by
      apply List.filter_eq_self.mpr
      simpa [ok] using hend
    have hle := (hsub.filter ok).length_le
    have hcard : good.toFinset.card = good.length :=
      List.toFinset_card_of_nodup (hnd.filter (fun i => ok (es.get i)))
    rw [hfiltered, ← hgood, List.length_map, ← hcard] at hle
    obtain ⟨E, he, hE⟩ := Finset.exists_subset_card_eq (hq.trans hle)
    refine ⟨V, E, ?_, hE, fun i hi => ?_⟩
    · rw [← hV, Finset.card_image_of_injective _ Fin.val_injective] at hS
      exact hS
    · have h := List.mem_filter.mp (List.mem_toFinset.mp (he hi))
      simpa [ok, endpoints, V] using h.2

open ComplexityTheory Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polySize polyLengthLe polyDecode polyEncode)

private def deleteStep (w : Bits) : Bits :=
  delimit (firstFrame w).tail ++
    (if (firstFrame w).isEmpty then afterFrame w else (afterFrame w).tail)

private theorem deleteStep_iter (x y : Bits) (t : ℕ) :
    (deleteStep^[t]) (delimit x ++ y) = delimit (x.drop t) ++ y.drop (min t x.length) := by
  induction t generalizing x y with
  | zero => simp
  | succ t ih =>
    cases x with
    | nil =>
      rw [Function.iterate_fixed (f := deleteStep) (by simp [deleteStep])]
      simp
    | cons b x =>
      rw [Function.iterate_succ_apply]
      rw [show deleteStep (delimit (b :: x) ++ y) = delimit x ++ y.tail by simp [deleteStep]]
      rw [ih]
      have h : min (t + 1) (x.length + 1) = min t x.length + 1 := by omega
      simp [h, List.drop_succ_cons, List.drop_tail]

private theorem polyDelete {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => (b x).drop (a x).length := by
  have hp : IsPolyTime deleteStep := polyPack (polyFirstFrame.comp polyTail)
    (polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame (polyAfterFrame.comp polyTail))
  have hi := hp.iterate 3 fun s => by
    have h := length_frames s
    simp only [length_bitEncode_bits, deleteStep]
    split <;> simp only [List.length_append, length_delimit, List.length_tail] <;> omega
  convert ((polyPack ha hb).comp hi).comp polyAfterFrame using 2 with s
  simp only [Function.comp_apply, deleteStep_iter, afterFrame_delimit, length_bitEncode_bits,
    List.length_append, length_delimit]
  congr 1
  omega

-- The reserve pays for each emitted block. Moving its bits to the output keeps
-- intermediate states small enough for bounded polynomial-time iteration.
private def emitBlock (f : Bits → ℕ → Bits) (state : Bits) : Bits :=
  let ctx := firstFrame state
  let counter := firstFrame (afterFrame state)
  let remaining := afterFrame (afterFrame state)
  let reserve := firstFrame remaining
  let chunk := f ctx counter.tail.length
  if counter.isEmpty || !decide (chunk.length ≤ reserve.length) then state
  else delimit ctx ++ (delimit counter.tail ++
    (delimit (reserve.drop chunk.length) ++ (chunk ++ afterFrame remaining)))

private theorem emitBlock_bound (f : Bits → ℕ → Bits) (s : Bits) :
    (emitBlock f s).length ≤ s.length + 3 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  dsimp only [emitBlock]
  split
  · omega
  · rename_i h
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
      not_not, List.length_tail] at h
    simp only [List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega

private theorem emitBlock_iter (f : Bits → ℕ → Bits) (ctx count reserve out : Bits)
    (steps : ℕ) (hs : count.length ≤ steps)
    (hr : ((List.range count.length).flatMap (f ctx)).length ≤ reserve.length) :
    afterFrame (afterFrame (afterFrame ((emitBlock f)^[steps]
      (delimit ctx ++ (delimit count ++ (delimit reserve ++ out)))))) =
      (List.range count.length).flatMap (f ctx) ++ out := by
  induction count generalizing steps reserve out with
  | nil =>
    rw [Function.iterate_fixed (f := emitBlock f) (by simp [emitBlock])]
    simp
  | cons b xs ih =>
    cases steps with
    | zero => simp at hs
    | succ s =>
      simp only [List.length_cons, List.range_succ, List.flatMap_append,
        List.flatMap_singleton, List.length_append] at hr
      have hfit : (f ctx xs.length).length ≤ reserve.length := by omega
      rw [Function.iterate_succ_apply]
      have hstep : emitBlock f (delimit ctx ++ (delimit (b :: xs) ++ (delimit reserve ++ out))) =
          delimit ctx ++ (delimit xs ++ (delimit (reserve.drop (f ctx xs.length).length) ++
            (f ctx xs.length ++ out))) := by simp [emitBlock, hfit]
      rw [hstep, ih _ _ _ (by simpa using hs) (by simp only [List.length_drop]; omega)]
      simp [List.range_succ, List.append_assoc]

private theorem polyEnumerate {ctx count : Bits → Bits} (hc : IsPolyTime ctx)
    (hn : IsPolyTime count) {f : Bits → ℕ → Bits}
    (hf : ∀ {x a : Bits → Bits}, IsPolyTime x → IsPolyTime a →
      IsPolyTime (fun s => f (x s) (a s).length)) :
    IsPolyTime fun s => (List.range (count s).length).flatMap (f (ctx s)) := by
  have hcount := polyAfterFrame.comp polyFirstFrame
  have hrest := polyAfterFrame.comp polyAfterFrame
  have hreserve := hrest.comp polyFirstFrame
  have hout := hrest.comp polyAfterFrame
  have hchunk := hf polyFirstFrame (hcount.comp polyTail)
  have hfit := (polyPair hreserve hchunk).comp polyLengthLe
  have hstep : IsPolyTime (emitBlock f) :=
    polyIte (IsPolyTime.combine Bool.or (hcount.comp polyIsEmpty) (polyNotB hfit))
      (polyDecode polyEncode) (polyPack polyFirstFrame (polyPack (hcount.comp polyTail)
        (polyPack (polyDelete hchunk hreserve) (polyAppend hchunk hout))))
  have hiter := hstep.iterate 9 fun s => by
    simp only [length_bitEncode_bits]
    have := emitBlock_bound f s
    omega
  obtain ⟨p, hp⟩ := (hf polyFirstFrame polyAfterFrame).length_bound
  let size (s : Bits) := (delimit (ctx s) ++ count s).length
  let reserve (s : Bits) := List.replicate ((Polynomial.X * p).eval (size s)) false
  let start (s : Bits) := delimit (ctx s) ++ (delimit (count s) ++ delimit (reserve s))
  have hstart : IsPolyTime start := polyPack hc (polyPack hn
    (((polyPack hc hn).comp (polySize (Polynomial.X * p))).comp polyDelimit))
  convert (hstart.comp hiter).comp hout using 2 with s
  apply Eq.symm
  have hbudget (k : ℕ) (hk : k ≤ (count s).length) :
      ((List.range k).flatMap (f (ctx s))).length ≤ k * p.eval (size s) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ (count s).length := by omega
      have h := hp (delimit (ctx s) ++ List.replicate k false)
      simp only [firstFrame_delimit, afterFrame_delimit, List.length_replicate] at h
      have hsize : (delimit (ctx s) ++ List.replicate k false).length ≤ size s := by
        simp [size, hk']
      simpa [List.range_succ, Nat.succ_mul] using
        Nat.add_le_add (ih hk') (h.trans (TM2Composition.eval_mono p hsize))
  have hr : ((List.range (count s).length).flatMap (f (ctx s))).length ≤ (reserve s).length := by
    apply (hbudget _ le_rfl).trans
    simp [reserve, size, Polynomial.eval_mul, Nat.add_mul]
  simpa [start] using emitBlock_iter f (ctx s) (count s) (reserve s) []
    ((bitEncode (start s)).length + 1) (by simp [start, length_bitEncode_bits]; omega) hr

private theorem polyLengthCode (f : Bits → Bits) (hf : IsPolyTime f) :
    IsPolyTime (fun x => bitEncode (f x).length) := by
  open Cslib.Complexity.PolynomialEncoding in
  open Cslib.Complexity.Karp in
  open MetaMathlibExt.TM2Program in
  have h : IsPolyTime (fun x : Bits => Computability.encodeNat x.length) := by
    apply Cslib.Complexity.Host.isPolyTime_reduction (c := UnaryNat.component false)
      (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
      (start := .emit .hv) (done := .done) (Equiv.refl Bool)
      _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
    intro x
    let init := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
      (x.map fun _ => EmitSS.U)
    have hi : init .A = cnt EmitSS.U x.length := by simp [init, cnt]
    obtain ⟨v, final, hrun, hout, _⟩ := UnaryNat.run_raw x.length [] false init hi
      (by simp [init]) (by simp [init]) (by simp [init]) (by simp [init])
    exact ⟨v, final, by simpa [init, UnaryNat.component] using hrun, by simpa using hout⟩
  exact hf.comp h

private theorem polyAddedLengthCode {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => bitEncode ((a x).length + (b x).length)) := by
  convert polyLengthCode _ (polyAppend ha hb) using 2 with x
  simp only [List.length_append]

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

private def unaryHead : Bits → Bits :=
  scan (fun active b => (active && b, if active && b then [true] else [])) (fun _ => []) true

private def unaryRest : Bits → Bits :=
  scan (fun active b => (active && b, if active then [] else [b])) (fun _ => []) true

private theorem unaryHead_spec (n : ℕ) (r : Bits) :
    unaryHead (List.replicate n true ++ false :: r) = List.replicate n true := by
  have empty (r : Bits) : scan (Q := Bool)
      (fun active b => (active && b, if active && b then [true] else [])) (fun _ => []) false r =
        [] := by
    induction r with
    | nil => rfl
    | cons b r ih => simpa [scan] using ih
  induction n with
  | zero => simpa [unaryHead, scan] using empty r
  | succ n ih => simpa [unaryHead, List.replicate_succ, scan] using congrArg (true :: ·) ih

private theorem unaryRest_spec (n : ℕ) (r : Bits) :
    unaryRest (List.replicate n true ++ false :: r) = r := by
  have same (r : Bits) : scan (Q := Bool)
      (fun active b => (active && b, if active then [] else [b])) (fun _ => []) false r = r := by
    induction r with
    | nil => rfl
    | cons b r ih => simp [scan, ih]
  induction n with
  | zero => simpa [unaryRest, scan] using same r
  | succ n ih => simpa [unaryRest, List.replicate_succ, scan] using ih

-- One bit for each unordered pair among the k selected vertices.
private def pairTally (k : ℕ) : Bits :=
  (List.range k).flatMap fun i => List.replicate i false

private theorem pairTally_length (k : ℕ) : (pairTally k).length = k.choose 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pairTally, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append, List.length_replicate]
    rw [← pairTally, ih, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

private theorem polyPairTally :
    IsPolyTime (fun x => pairTally (unaryHead x).length) := by
  apply polyEnumerate (polyConst []) (polyScan _ _ _ : IsPolyTime unaryHead)
    (f := fun _ i => List.replicate i false)
  intro x i _ hi
  simpa [Function.comp_def] using hi.comp (polySize Polynomial.X)

-- Encode a tuple of raw fields, delimiting all but its final component.
private def fieldTuple (fields : List (Bits → Bits)) (last : Bits → Bits) (x : Bits) : Bits :=
  fields.foldr (fun field rest => delimit (field x) ++ rest) (last x)

private theorem polyFieldTuple {fields : List (Bits → Bits)} {last : Bits → Bits}
    (hf : ∀ f ∈ fields, IsPolyTime f) (hl : IsPolyTime last) :
    IsPolyTime (fieldTuple fields last) := by
  induction fields with
  | nil => exact hl
  | cons f fs ih =>
    exact polyPack (hf _ List.mem_cons_self) (ih fun g hg => hf g (List.mem_cons_of_mem _ hg))

private def sourceFields : Bits → Bits :=
  fieldTuple [unaryHead ∘ unaryRest, firstFrame ∘ afterFrame ∘ cliqueToDensest, unaryHead]
    (fun x => pairTally (unaryHead x).length)

private theorem polySourceFields : IsPolyTime sourceFields := by
  apply polyFieldTuple _ polyPairTally
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact (polyScan _ _ _ : IsPolyTime unaryRest).comp (polyScan _ _ _ : IsPolyTime unaryHead)
  · exact isPolyTime_cliqueToDensest.comp (polyAfterFrame.comp polyFirstFrame)
  · exact polyScan _ _ _

private structure LayoutFields where
  vertices : Bits
  edges : Bits
  size : Bits
  threshold : Bits

private def readFields (x : Bits) : LayoutFields :=
  let graph := afterFrame x
  let counts := afterFrame graph
  ⟨firstFrame x, firstFrame graph, firstFrame counts, afterFrame counts⟩

private theorem readFields_tuple (v e k q : Bits) :
    readFields (delimit v ++ (delimit e ++ (delimit k ++ q))) = ⟨v, e, k, q⟩ := by
  simp [readFields]

private def edgeCountField (x : Bits) := frameMarks (readFields x).edges

private def earlyField (x : Bits) :=
  (readFields x).vertices ++ edgeCountField x ++ (readFields x).threshold ++ [true]

private def middleField (x : Bits) :=
  edgeCountField x ++ (readFields x).size ++ (readFields x).size ++ [true]

private def lateField (x : Bits) :=
  let fields := readFields x
  fields.vertices ++ fields.size ++ fields.threshold ++ fields.threshold ++ [true]

private def machineField (x : Bits) := earlyField x ++ (readFields x).size

private def jobField (x : Bits) :=
  (readFields x).vertices ++ (edgeCountField x ++ (earlyField x ++ (middleField x ++ lateField x)))

private def secondField (x : Bits) := (readFields x).vertices ++ edgeCountField x ++ earlyField x

private def thirdField (x : Bits) := secondField x ++ middleField x

private theorem polyVertices : IsPolyTime (fun x => (readFields x).vertices) := polyFirstFrame
private theorem polyEdges : IsPolyTime (fun x => (readFields x).edges) :=
  polyAfterFrame.comp polyFirstFrame
private theorem polySizeField : IsPolyTime (fun x => (readFields x).size) :=
  (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
private theorem polyThreshold : IsPolyTime (fun x => (readFields x).threshold) :=
  (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
private theorem polyEdgeCount : IsPolyTime edgeCountField := polyEdges.comp (polyScan _ _ _)

private theorem polyEarly : IsPolyTime earlyField :=
  polyAppend (polyAppend (polyAppend polyVertices polyEdgeCount) polyThreshold) (polyConst [true])

private theorem polyMiddle : IsPolyTime middleField :=
  polyAppend (polyAppend (polyAppend polyEdgeCount polySizeField) polySizeField) (polyConst [true])

private theorem polyLate : IsPolyTime lateField :=
  polyAppend (polyAppend (polyAppend (polyAppend polyVertices polySizeField)
    polyThreshold) polyThreshold) (polyConst [true])

private theorem polyMachine : IsPolyTime machineField := polyAppend polyEarly polySizeField

private theorem polyJobField : IsPolyTime jobField :=
  polyAppend polyVertices (polyAppend polyEdgeCount (polyAppend polyEarly
    (polyAppend polyMiddle polyLate)))

private theorem polySecond : IsPolyTime secondField :=
  polyAppend (polyAppend polyVertices polyEdgeCount) polyEarly

private theorem polyThird : IsPolyTime thirdField := polyAppend polySecond polyMiddle

private def pairCode (a b : Bits) : Bits := delimit (delimit a ++ b)

private theorem polyPairCode {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun x => pairCode (a x) (b x) :=
  (polyPack ha hb).comp polyDelimit

private def crossRow (a b s : Bits → Bits) (x : Bits) (i : ℕ) : Bits :=
  (List.range (s x).length).flatMap fun j =>
    pairCode (bitEncode ((a x).length + i)) (bitEncode ((b x).length + j))

private def encodedCross (a r b s : Bits → Bits) (x : Bits) : Bits :=
  (List.range (r x).length).flatMap (crossRow a b s x)

private theorem polyEncodedCross {a r b s : Bits → Bits}
    (ha : IsPolyTime a) (hr : IsPolyTime r) (hb : IsPolyTime b) (hs : IsPolyTime s) :
    IsPolyTime (encodedCross a r b s) := by
  unfold encodedCross
  apply polyEnumerate (polyDecode polyEncode) hr (f := crossRow a b s)
  intro x i hx hi
  unfold crossRow
  apply polyEnumerate (polyDecode polyEncode) (hx.comp hs) (f := fun z j =>
    pairCode (bitEncode ((a (x z)).length + (i z).length)) (bitEncode ((b (x z)).length + j)))
  intro z j hz hj
  exact polyPairCode (polyAddedLengthCode ((hz.comp hx).comp ha) (hz.comp hi))
    (polyAddedLengthCode ((hz.comp hx).comp hb) hj)

private def edgeArcCode (x : Bits) (i : ℕ) : Bits :=
  let p := frameAt (bitEncode i) ((readFields x).edges)
  let target := bitEncode (((readFields x).vertices).length + i)
  pairCode (firstFrame p) target ++ pairCode (afterFrame p) target

private def edgeArcsCode (x : Bits) : Bits :=
  (List.range (edgeCountField x).length).flatMap (edgeArcCode x)

private theorem polyEdgeArcs : IsPolyTime edgeArcsCode := by
  unfold edgeArcsCode
  apply polyEnumerate (polyDecode polyEncode) polyEdgeCount (f := edgeArcCode)
  intro x i hx hi
  have hp := polyFrameAt (polyLengthCode i hi) (hx.comp polyEdges)
  have ht := polyAddedLengthCode (hx.comp polyVertices) hi
  exact polyAppend (polyPairCode (hp.comp polyFirstFrame) ht)
    (polyPairCode (hp.comp polyAfterFrame) ht)

private def arcsCode (x : Bits) : Bits :=
  let first := fun w => (readFields w).vertices ++ edgeCountField w
  [edgeArcsCode x,
    encodedCross first earlyField secondField middleField x,
    encodedCross first earlyField thirdField lateField x,
    encodedCross secondField middleField thirdField lateField x].flatten

private theorem polyArcs : IsPolyTime arcsCode := by
  have hfirst := polyAppend polyVertices polyEdgeCount
  exact polyAppend polyEdgeArcs
    (polyAppend (polyEncodedCross hfirst polyEarly polySecond polyMiddle)
      (polyAppend (polyEncodedCross hfirst polyEarly polyThird polyLate)
        (polyAppend (polyEncodedCross polySecond polyMiddle polyThird polyLate) (polyConst []))))

private def stageCode (x : Bits) : Bits :=
  delimit ((List.range (machineField x).length).flatMap fun i => delimit (bitEncode i))

private theorem polyStage : IsPolyTime stageCode :=
  (polyEnumerate (polyDecode polyEncode) polyMachine (f := fun _ i => delimit (bitEncode i))
    (fun _ hi => (polyLengthCode _ hi).comp polyDelimit)).comp polyDelimit

private def jobsCode (x : Bits) : Bits :=
  (jobField x).flatMap fun _ => delimit (bitEncode ([1] : List ℕ))

private theorem polyJobs : IsPolyTime jobsCode := by
  have h := polyScan (Q := Unit) (fun _ _ => ((), delimit (bitEncode ([1] : List ℕ))))
    (fun _ => []) ()
  have he (w : Bits) : scan (Q := Unit) (fun _ _ => ((), delimit (bitEncode ([1] : List ℕ))))
      (fun _ => []) () w = w.flatMap (fun _ => delimit (bitEncode ([1] : List ℕ))) := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [scan, ih]
  rw [funext he] at h
  exact polyJobField.comp h

private def emitSchedule : Bits → Bits :=
  fieldTuple [fun x => bitEncode (machineField x).length, stageCode, jobsCode, arcsCode]
    (fun x => bitEncode (6 * (machineField x).length))

private theorem polyEmitSchedule : IsPolyTime emitSchedule := by
  apply polyFieldTuple
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact polyLengthCode _ polyMachine
    · exact polyStage
    · exact polyJobs
    · exact polyArcs
  · have h := polyLengthCode _ (polyMachine.comp (polySize (Polynomial.C 6 * Polynomial.X)))
    simpa [Function.comp_def, Polynomial.eval_mul] using h

private def convert (x : Bits) : Bits :=
  if (cliqueToDensest x).isEmpty then [] else emitSchedule (sourceFields x)

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private theorem countFrames_encode {α : Type} [BitstringEncoding α] (xs : List α) :
    (frameMarks (bitEncode xs)).length = xs.length := by
  rw [show bitEncode xs = ((xs.map bitEncode).map delimit).flatten by rfl, frameMarks_frames]
  simp

private theorem sourceFields_encode (k n : ℕ) (bits : Bits)
    (h : bits.length = (pairs n).length) :
    sourceFields (encodeKG k n bits) =
      delimit (List.replicate n true) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
        (delimit (List.replicate k true) ++ pairTally k)) := by
  have hparse : cliqueToDensest (encodeKG k n bits) =
      bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
    simp [cliqueToDensest, h]
  change _ = delimit _ ++ (delimit _ ++ (delimit _ ++ _))
  simp only [sourceFields, fieldTuple, List.foldr_cons, List.foldr_nil, Function.comp_apply, hparse]
  change delimit _ ++ (delimit (firstFrame (afterFrame (delimit (bitEncode n) ++
    (delimit (bitEncode (edgesOfBits n bits)) ++ _)))) ++ _) = _
  simp [encodeKG, unaryRest_spec, unaryHead_spec]

private theorem encodedCross_eq {a r b s : Bits → Bits} (x : Bits) :
    encodedCross a r b s x = bitEncode
      (cross (a x).length (r x).length (b x).length (s x).length) := by
  simp only [encodedCross, cross, bitEncode_eq_flatMap, List.flatMap_assoc, List.flatMap_map]
  rfl

private theorem encode_edgeAt (es : List (ℕ × ℕ)) (i : ℕ) (hi : i < es.length) :
    frameAt (bitEncode i) (bitEncode es) = bitEncode es[i] := by
  change frameAt (bitEncode i) (((es.map bitEncode).map delimit).flatten) = _
  rw [frameAt, undelimitBlocks_flatten_delimit, BinaryNatEncoding.bitEncode_nat,
    Computability.decode_encodeNat]
  change (es.map bitEncode).getD i [] = _
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map]

private theorem encode_layout (x : Bits) (n k q : ℕ) (es : List (ℕ × ℕ))
    (hn : ((readFields x).vertices).length = n) (hes : (readFields x).edges = bitEncode es)
    (hk : ((readFields x).size).length = k) (hq : ((readFields x).threshold).length = q) :
    emitSchedule x = bitEncode (layout n es k q) := by
  have he : (edgeCountField x).length = es.length := by
    simp only [edgeCountField, hes, countFrames_encode]
  have ha : (earlyField x).length = early n es.length q := by
    simp [earlyField, early, hn, he, hq, Nat.add_assoc]
  have hb : (middleField x).length = middle es.length k := by
    simp [middleField, middle, he, hk]; omega
  have hc : (lateField x).length = late n k q := by
    simp [lateField, late, hn, hk, hq]; omega
  have hm : (machineField x).length = machines n es.length k q := by
    simp [machineField, ha, hk, early, machines]; omega
  have hN : (jobField x).length = jobCount n es.length k q := by
    simp [jobField, hn, he, ha, hb, hc]
  have h₂ : (secondField x).length = secondIndex n es.length q := by
    simp [secondField, secondIndex, firstIndex, hn, he, ha, Nat.add_assoc]
  have h₃ : (thirdField x).length = thirdIndex n es.length k q := by
    simp [thirdField, thirdIndex, h₂, hb]
  have hstage : stageCode x = bitEncode [List.range (machines n es.length k q)] := by
    rw [stageCode, hm, bitEncode_eq_flatMap, List.flatMap_singleton, ← bitEncode_eq_flatMap]
  have hjobs : jobsCode x = bitEncode (List.replicate (jobCount n es.length k q) [1]) := by
    rw [jobsCode, bitEncode_eq_flatMap (List.replicate _ _), ← hN]
    generalize jobField x = l
    induction l with
    | nil => rfl
    | cons b l ih => simp [List.replicate_succ, ih]
  have harcs : edgeArcsCode x = bitEncode
      ((List.range es.length).flatMap fun i =>
        let p := es.getD i (0, 0)
        [(p.1, n + i), (p.2, n + i)]) := by
    rw [bitEncode_eq_flatMap]
    simp only [edgeArcsCode, he, List.flatMap_assoc]
    apply List.flatMap_congr
    intro i h
    have hi := List.mem_range.mp h
    rw [edgeArcCode, hn, hes, encode_edgeAt es i hi, List.getD_eq_getElem _ _ hi]
    rcases hpair : es[i] with ⟨a, b⟩
    change pairCode (firstFrame (delimit (bitEncode a) ++ bitEncode b)) (bitEncode (n + i)) ++
      pairCode (afterFrame (delimit (bitEncode a) ++ bitEncode b)) (bitEncode (n + i)) = _
    simp [pairCode]
    rfl
  have hp : arcsCode x = bitEncode (precedence n es k q) := by
    simp only [arcsCode, encodedCross_eq, List.length_append, hn, he, ha, hb, hc, h₂, h₃, harcs,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    simp only [precedence, firstIndex, bitEncode_eq_flatMap, List.flatMap_append,
      List.append_assoc]
  simp only [emitSchedule, fieldTuple, List.foldr_cons, List.foldr_nil]
  rw [hm, hstage, hjobs, hp]
  rfl

private theorem convert_correct (x : Bits) :
    cliqueDec x = multipurposeFlowShopPrecedenceTotalCompletionTimeDec (convert x) := by
  classical
  have reject : multipurposeFlowShopPrecedenceTotalCompletionTimeDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    rw [show convert x = [] by simp [convert, cliqueToDensest, hx], reject]
    exact kgDec_of_decodeKG_eq_none (P := fun _ k G => ∃ s, G.IsNClique k s) hx
  | some data =>
    obtain ⟨k, n, bits⟩ := data
    have henc := decodeKG_eq_some_iff.mp hx
    subst x
    by_cases h : bits.length = (pairs n).length
    · have hne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
        have he : cliqueToDensest (encodeKG k n bits) =
            bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by simp [cliqueToDensest, h]
        rw [he]
        change (delimit (bitEncode n) ++ _).isEmpty = false
        cases bitEncode n <;> rfl
      simp only [convert, hne, Bool.false_eq_true, ite_false, sourceFields_encode k n bits h]
      let s := delimit (List.replicate n true) ++ (delimit (bitEncode (edgesOfBits n bits)) ++
        (delimit (List.replicate k true) ++ pairTally k))
      have hs := encode_layout s n k (k.choose 2) (edgesOfBits n bits)
        (by simp [s, readFields_tuple]) (by simp [s, readFields_tuple])
        (by simp [s, readFields_tuple]) (by simp [s, readFields_tuple, pairTally_length])
      rw [hs, Bool.eq_iff_iff]
      change kgDec _ _ = true ↔ _
      rw [kgDec_encodeKG_eq_true]
      have hb : ∀ p ∈ edgesOfBits n bits, p.1 < n ∧ p.2 < n := by
        intro p hp
        obtain ⟨⟨q, b⟩, hq, he⟩ := List.mem_filterMap.mp hp
        have hqp : q = p := by cases b <;> simp_all
        subst q
        have hpair := (List.of_mem_zip hq).1
        obtain ⟨a, b⟩ := p
        exact ⟨(mem_pairs.mp hpair).1.trans (mem_pairs.mp hpair).2, (mem_pairs.mp hpair).2⟩
      simp only [h, true_and, multipurposeFlowShopPrecedenceTotalCompletionTimeDec,
        bitDecode_bitEncode, decide_eq_true_eq, layout_wellFormed hb]
      rw [layout_schedule hb, chosen_edges_iff hb, feasible_edges_iff h]
    · have href : cliqueToDensest (encodeKG k n bits) = [] := by
        simp [cliqueToDensest, h]
      have hclique : cliqueDec (encodeKG k n bits) = false := by
        apply Bool.eq_false_iff.mpr
        change ¬ kgDec _ _ = true
        simp [kgDec_encodeKG_eq_true, h]
      simpa [convert, href, reject] using hclique

/-- **SAT reduces to `FMPM|prec; p_ij = 1|ΣC_i`.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Brucker (2007), Chapter 10 and Table 5.3; Lenstra and
Rinnooy Kan (1978); Brucker and Knust, *Complexity results for scheduling problems*. -/
public theorem satDec_polyManyOneRed_multipurposeFlowShopPrecedenceTotalCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec multipurposeFlowShopPrecedenceTotalCompletionTimeDec := by
  have hmap : IsPolyTime convert :=
    polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
      (polySourceFields.comp polyEmitSchedule)
  exact ⟨convert ∘ reduceClique, isPolyTime_reduceClique.comp hmap,
    fun x => (satDec_eq_cliqueDec_reduceClique x).trans (convert_correct (reduceClique x))⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopPrecedenceTotalCompletionTime
