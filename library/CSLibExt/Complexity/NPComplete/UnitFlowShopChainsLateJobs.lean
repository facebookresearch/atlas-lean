/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobsDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Logics.Propositional.CookReckhowProperties
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to two-machine unit-time flow shop with chains and late jobs

`satDec_polyManyOneRed_unitFlowShopChainsLateJobs` gives a reduction through CLIQUE.
A clock chain reserves the even start times up to the last vertex deadline. A vertex chain
must complete a long prefix before it can earn its first on-time job. The remaining odd slots
can accommodate at most `k` such prefixes, and the late-job bound forces `k` chains to meet
every stage deadline. At the stage for a nonedge, each endpoint needs one extra slot and only
one extra slot is available. Conversely, a clique of size `k` gives a schedule by assigning
that slot to its selected endpoint whenever one exists.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs

open UnitFlowShopTransportationDelays (IsUnitFlowShopSchedule)
open TwoProcessorUnitFlowShopChainsTardiness
  (TwoProcessorUnitFlowShopChainsTardinessInstance Job dueDate Arc WellFormed)
open Finset

private structure Layout where
  n : ℕ
  k : ℕ
  m : ℕ
  spare : ℕ
  mark : Fin n → Fin m → Bool

private def Layout.entry (a : Layout) : ℕ := a.k * (2 * a.m) + 2

private abbrev Layout.width (a : Layout) : ℕ := a.entry + 2 * a.m

private def Layout.limit (a : Layout) : ℕ := a.k * a.width + 1

private def Layout.budget (a : Layout) : ℕ := a.n * (a.entry + a.m) + a.spare * a.m

private def Layout.clock (a : Layout) : ℕ := a.limit + a.budget + 1

private def Layout.capacity (a : Layout) (s : Fin a.m) : ℕ :=
  a.k * (a.entry + 2 * s.val + 1) + 1

private def Layout.point (a : Layout) (v : Fin a.n) (s : Fin a.m) : Fin a.width :=
  ⟨a.entry + 2 * s.val + (a.mark v s).toNat, by
    have hs := s.isLt
    have hb : (a.mark v s).toNat ≤ 1 := by cases a.mark v s <;> decide
    unfold Layout.width
    omega⟩

private theorem Layout.point_injective (a : Layout) (v : Fin a.n) :
    Function.Injective (a.point v) := by
  intro s t h
  have he := congrArg Fin.val h
  change a.entry + 2 * s.val + (a.mark v s).toNat =
    a.entry + 2 * t.val + (a.mark v t).toNat at he
  have hs : (a.mark v s).toNat ≤ 1 := by cases a.mark v s <;> decide
  have ht : (a.mark v t).toNat ≤ 1 := by cases a.mark v t <;> decide
  exact Fin.ext (by omega)

private theorem Layout.capacity_le_limit (a : Layout) (s : Fin a.m) :
    a.capacity s ≤ a.limit := by
  unfold Layout.capacity Layout.limit Layout.width
  have := s.isLt
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1

private abbrev Task (a : Layout) := Fin a.clock ⊕ (Fin a.n × Fin a.width)

private def Before {a : Layout} : Task a → Task a → Prop
  | .inl i, .inl j => i.val + 1 = j.val
  | .inr (v, i), .inr (w, j) => v = w ∧ i.val + 1 = j.val
  | _, _ => False

private def deadline (a : Layout) : Task a → ℕ
  | .inl i => 2 * i.val + 2
  | .inr (v, j) =>
    if h : a.entry ≤ j.val then
      let s : Fin a.m := ⟨(j.val - a.entry) / 2, by
        have := j.isLt
        unfold Layout.width at this
        omega⟩
      if a.point v s = j then 2 * a.capacity s + 1 else 0
    else 0

private theorem deadline_point (a : Layout) (v : Fin a.n) (s : Fin a.m) :
    deadline a (.inr (v, a.point v s)) = 2 * a.capacity s + 1 := by
  have hb : (a.mark v s).toNat ≤ 1 := by cases a.mark v s <;> decide
  have he : a.entry ≤ (a.point v s).val := by simp only [Layout.point]; omega
  simp only [deadline, dite_eq_left he]
  have hlt : ((a.point v s).val - a.entry) / 2 < a.m := by
    have := s.isLt
    simp only [Layout.point]
    omega
  have hs : (⟨((a.point v s).val - a.entry) / 2, hlt⟩ : Fin a.m) = s := by
    apply Fin.ext
    simp only [Layout.point]
    omega
  simp [hs]

private theorem deadline_zero (a : Layout) (v : Fin a.n) (j : Fin a.width)
    (h : ∀ s, a.point v s ≠ j) : deadline a (.inr (v, j)) = 0 := by
  simp [deadline, h]

private def OnTime {a : Layout} (t : Task a → ℕ) (j : Task a) : Prop :=
  t j + 2 ≤ deadline a j

open scoped Classical in
private def Fits (a : Layout) : Prop :=
  ∃ t : Task a → ℕ, Function.Injective t ∧
    (∀ i j, Before i j → t i + 2 ≤ t j) ∧
    (univ.filter fun j => ¬ OnTime t j).card ≤ a.budget

private theorem chain_separation {c : ℕ} (t : Fin c → ℕ)
    (h : ∀ i j, i.val + 1 = j.val → t i + 2 ≤ t j)
    {i j : Fin c} (hij : i ≤ j) : t i + 2 * (j.val - i.val) ≤ t j := by
  have step (d : ℕ) (hd : i.val + d < c) :
      t i + 2 * d ≤ t ⟨i.val + d, hd⟩ := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hprev : i.val + d < c := by omega
      have hnext := h ⟨i.val + d, hprev⟩ ⟨i.val + (d + 1), hd⟩ (by simp [Nat.add_assoc])
      have := ih hprev
      omega
  have he : i.val + (j.val - i.val) = j.val := Nat.add_sub_of_le hij
  have hs := step (j.val - i.val) (by rw [he]; exact j.isLt)
  simpa only [Fin.mk.injEq, he, Fin.eta] using hs

private theorem Layout.budget_add {a : Layout} (ha : a.k + a.spare = a.n) :
    a.budget + a.k * a.m = a.n * a.width := by
  unfold Layout.budget Layout.width
  calc
    _ = a.n * (a.entry + a.m) + (a.k + a.spare) * a.m := by ring
    _ = _ := by rw [ha]; ring

open scoped Classical in
private theorem clock_exact {a : Layout} {t : Task a → ℕ}
    (hs : ∀ i j, Before i j → t i + 2 ≤ t j)
    (hb : (univ.filter fun j => ¬ OnTime t j).card ≤ a.budget)
    (i : Fin a.clock) (hi : i.val < a.limit) : t (.inl i) = 2 * i.val := by
  have sep (x y : Fin a.clock) (h : x ≤ y) :
      t (.inl x) + 2 * (y.val - x.val) ≤ t (.inl y) :=
    chain_separation _ (fun x y => hs (.inl x) (.inl y)) h
  have hzero : 0 < a.clock := by simp [Layout.clock]
  have hlo : 2 * i.val ≤ t (.inl i) := by
    have := sep ⟨0, hzero⟩ i (Nat.zero_le _)
    simpa using Nat.le_trans (Nat.le_add_left _ _) this
  -- A delay here propagates to every job in the final block of the clock chain.
  by_contra hne
  let f (j : Fin (a.budget + 1)) : Task a :=
    .inl ⟨a.limit + j.val, by have := j.isLt; unfold Layout.clock; omega⟩
  have hf : Function.Injective f := by
    intro j k he
    apply Fin.ext
    injection he with he
    have := congrArg Fin.val he
    dsimp [f] at this
    omega
  have hbound : Fintype.card (Fin (a.budget + 1)) ≤
      (univ.filter fun j => ¬ OnTime t j).card := by
    rw [← card_univ]
    apply card_le_card_of_injOn f
    · intro j _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have ht := sep i ⟨a.limit + j.val, by have := j.isLt; unfold Layout.clock; omega⟩
        (by change i.val ≤ a.limit + j.val; omega)
      change ¬ t (.inl ⟨a.limit + j.val, _⟩) + 2 ≤ 2 * (a.limit + j.val) + 2
      change t (.inl i) + 2 * (a.limit + j.val - i.val) ≤
        t (.inl ⟨a.limit + j.val, _⟩) at ht
      omega
    · exact hf.injOn
  simp only [Fintype.card_fin] at hbound
  omega

private theorem clock_excludes_even {a : Layout} {t : Task a → ℕ}
    (ht : Function.Injective t)
    (hc : ∀ i : Fin a.clock, i.val < a.limit → t (.inl i) = 2 * i.val)
    (v : Fin a.n) (j : Fin a.width) {q : ℕ} (hq : q ≤ a.limit)
    (h : t (.inr (v, j)) + 2 ≤ 2 * q + 1) : t (.inr (v, j)) % 2 = 1 := by
  let b := t (.inr (v, j))
  have hb : b / 2 < a.limit := by dsimp [b]; omega
  let i : Fin a.clock := ⟨b / 2, by unfold Layout.clock; omega⟩
  by_contra hne
  have he := hc i hb
  have hmod : b % 2 ≠ 1 := hne
  have htime : t (.inl i) = t (.inr (v, j)) := by
    change t (.inl i) = b
    change t (.inl i) = 2 * (b / 2) at he
    omega
  have heq := ht htime
  cases heq

open scoped Classical in
private theorem prefix_capacity {a : Layout} {t : Task a → ℕ}
    (ht : Function.Injective t)
    (hc : ∀ i : Fin a.clock, i.val < a.limit → t (.inl i) = 2 * i.val)
    (S : Finset (Fin a.n)) (p : Fin a.n → ℕ) (hp : ∀ v, p v ≤ a.width)
    (q : ℕ) (hq : q ≤ a.limit)
    (hd : ∀ v ∈ S, ∀ j : Fin a.width, j.val < p v → t (.inr (v, j)) + 2 ≤ 2 * q + 1) :
    ∑ v ∈ S, p v ≤ q := by
  let e (x : (v : S) × Fin (p v.val)) : Task a :=
    .inr (x.1.val, ⟨x.2.val, x.2.isLt.trans_le (hp _)⟩)
  have he : Function.Injective e := by
    rintro ⟨v, i⟩ ⟨w, j⟩ h
    injection h with h
    obtain ⟨hvw, hij⟩ := Prod.mk.inj h
    have hvw' : v = w := Subtype.ext hvw
    subst w
    have heq : i = j := Fin.ext (congrArg (fun z : Fin a.width => z.val) hij)
    subst j
    rfl
  have hd' (x : (v : S) × Fin (p v.val)) : t (e x) + 2 ≤ 2 * q + 1 :=
    hd _ x.1.property _ x.2.isLt
  let f (x : (v : S) × Fin (p v.val)) : Fin q := ⟨t (e x) / 2, by have := hd' x; omega⟩
  have hf : Function.Injective f := by
    intro x y h
    have hdiv := congrArg Fin.val h
    change t (e x) / 2 = t (e y) / 2 at hdiv
    have hx := clock_excludes_even ht hc _ _ hq (hd' x)
    have hy := clock_excludes_even ht hc _ _ hq (hd' y)
    change t (e x) % 2 = 1 at hx
    change t (e y) % 2 = 1 at hy
    exact he (ht (by omega))
  simpa [Fintype.card_sigma, Finset.sum_attach] using Fintype.card_le_of_injective f hf

open scoped Classical in
private theorem fits_clique {a : Layout} (ha : a.k + a.spare = a.n) (hm : 0 < a.m)
    (h : Fits a) :
    ∃ S : Finset (Fin a.n), S.card = a.k ∧
      ∀ s : Fin a.m, (S.filter fun v => a.mark v s = true).card ≤ 1 := by
  obtain ⟨t, ht, hprec, hlate⟩ := h
  have hc := clock_exact hprec hlate
  let S := univ.filter fun v : Fin a.n => ∃ s : Fin a.m, OnTime t (.inr (v, a.point v s))
  have hsep (v : Fin a.n) {i j : Fin a.width} (hij : i ≤ j) :
      t (.inr (v, i)) ≤ t (.inr (v, j)) :=
    (Nat.le_add_right _ _).trans (chain_separation _ (fun i j h =>
      hprec (.inr (v, i)) (.inr (v, j)) ⟨rfl, h⟩) hij)
  have hentry := prefix_capacity ht hc S (fun _ => a.entry)
    (fun _ => by simp [Layout.width]) _ le_rfl (fun v hv j hj => by
      obtain ⟨s, hs⟩ := (mem_filter.mp hv).2
      unfold OnTime at hs
      rw [deadline_point] at hs
      have hp : j ≤ a.point v s := by
        change j.val ≤ a.entry + 2 * s.val + (a.mark v s).toNat
        omega
      have := hsep v hp
      have := a.capacity_le_limit s
      omega)
  rw [sum_const, Nat.nsmul_eq_mul] at hentry
  have hcS : S.card ≤ a.k := by
    by_contra! hgt
    have hh := Nat.mul_le_mul_right a.entry (Nat.succ_le_of_lt hgt)
    unfold Layout.limit Layout.width at hentry
    rw [Nat.succ_mul] at hh
    rw [Nat.mul_add] at hentry
    unfold Layout.entry at hh hentry
    omega
  let R := (univ : Finset (Fin a.n × Fin a.m)).filter
    fun x => OnTime t (.inr (x.1, a.point x.1 x.2))
  have hemb : Function.Injective (fun x : Fin a.n × Fin a.m => (x.1, a.point x.1 x.2)) := by
    rintro ⟨v, s⟩ ⟨w, r⟩ h
    obtain ⟨rfl, he⟩ := Prod.mk.inj h
    cases a.point_injective v he
    rfl
  have hnonclock : ((univ : Finset (Fin a.n × Fin a.width)).filter
      fun x => OnTime t (.inr x)) = R.map ⟨_, hemb⟩ := by
    ext x
    rcases x with ⟨v, j⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk, R]
    constructor
    · intro hj
      by_contra hn
      have hz := deadline_zero a v j (fun s he => hn ⟨(v, s), by simpa only [he] using hj,
        Prod.ext rfl he⟩)
      unfold OnTime at hj
      rw [hz] at hj
      omega
    · rintro ⟨⟨w, s⟩, hs, he⟩
      cases he
      exact hs
  have hR : a.k * a.m ≤ R.card := by
    let Z : Finset (Fin a.n × Fin a.width) :=
      univ.filter (fun x => ¬ OnTime t (.inr x))
    have hZ : Z.card ≤ a.budget := by
      refine (card_le_card_of_injOn Sum.inr ?_ Sum.inr_injective.injOn).trans hlate
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    have hcard := card_filter_add_card_filter_not
      (s := (univ : Finset (Fin a.n × Fin a.width))) (fun x => OnTime t (.inr x))
    rw [hnonclock, card_map, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin] at hcard
    change R.card + Z.card = a.n * a.width at hcard
    have := a.budget_add ha
    omega
  have hsubset : R ⊆ S ×ˢ (univ : Finset (Fin a.m)) := by
    intro x hx
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, x.2, (mem_filter.mp hx).2⟩, mem_univ _⟩
  have hsize := card_le_card hsubset
  rw [card_product, card_univ, Fintype.card_fin] at hsize
  have heS : S.card = a.k := by
    apply le_antisymm hcS
    exact Nat.le_of_mul_le_mul_right (hR.trans hsize) hm
  have hfull := eq_of_subset_of_card_le hsubset (by
    rw [card_product, card_univ, Fintype.card_fin, heS]
    exact hR)
  refine ⟨S, heS, fun s => ?_⟩
  have hcap := prefix_capacity ht hc S
    (fun v => (a.point v s).val + 1) (fun v => (a.point v s).isLt) _ (a.capacity_le_limit s)
    (fun v hv j hj => by
      have hRmem : (v, s) ∈ R := hfull.symm ▸ mem_product.mpr ⟨hv, mem_univ _⟩
      have hr := (mem_filter.mp hRmem).2
      change OnTime t (.inr (v, a.point v s)) at hr
      unfold OnTime at hr
      rw [deadline_point] at hr
      have hh := hsep v (i := j) (j := a.point v s) (Nat.le_of_lt_succ hj)
      omega)
  simp only [Layout.point, add_right_comm (a.entry + 2 * s.val), sum_add_distrib,
    sum_const, Nat.nsmul_eq_mul, heS, Layout.capacity] at hcap
  have hsum : (∑ v ∈ S, (a.mark v s).toNat) = (S.filter fun v => a.mark v s = true).card := by
    rw [Finset.card_filter]
    exact sum_congr rfl fun v _ => by cases a.mark v s <;> rfl
  rw [Nat.mul_add, Nat.mul_add] at hcap
  simp only [Nat.mul_one] at hcap
  omega

private theorem row_lt {k r s i j : ℕ} (hrs : r < s) (hi : i < k) :
    r * k + i < s * k + j := by
  have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt hrs)
  rw [Nat.succ_mul] at this
  omega

private theorem row_injective {k r s i j : ℕ} (hi : i < k) (hj : j < k)
    (h : r * k + i = s * k + j) : r = s ∧ i = j := by
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · exact (ne_of_lt (row_lt (j := j) hlt hi) h).elim
  · exact ⟨rfl, Nat.add_left_cancel h⟩
  · exact (ne_of_lt (row_lt (j := i) hgt hj) h.symm).elim

open scoped Classical in
private noncomputable def front {k : ℕ} (P : Fin k → Prop) : Equiv.Perm (Fin k) :=
  if h : ∃ i, P i then Equiv.swap h.choose ⟨0, Nat.zero_lt_of_lt h.choose.isLt⟩ else Equiv.refl _

open scoped Classical in
private theorem front_zero {k : ℕ} {P : Fin k → Prop}
    (hP : ∀ i j, P i → P j → i = j) {i : Fin k} (hi : P i) :
    (front P i).val = 0 := by
  unfold front
  rw [dite_eq_left (show ∃ j, P j from ⟨i, hi⟩)]
  generalize (show ∃ j, P j from ⟨i, hi⟩) = h
  rw [← hP h.choose i h.choose_spec hi, Equiv.swap_apply_left]

open scoped Classical in
private theorem clique_fits {a : Layout} (ha : a.k + a.spare = a.n) (S : Finset (Fin a.n))
    (hS : S.card = a.k) (hm : ∀ s : Fin a.m, (S.filter fun v => a.mark v s = true).card ≤ 1) :
    Fits a := by
  let e : S ≃ Fin a.k := Fintype.equivFinOfCardEq (by simpa using hS)
  -- Order each row of clique vertices with its marked endpoint first, if present.
  let P (j : Fin a.width) (r : Fin a.k) :=
    ∃ s : Fin a.m, a.mark (e.symm r).val s = true ∧ a.point (e.symm r).val s = j
  have unique (j : Fin a.width) (r r' : Fin a.k) (h : P j r) (h' : P j r') : r = r' := by
    obtain ⟨s, hs, hjs⟩ := h
    obtain ⟨s', hs', hjs'⟩ := h'
    have he : s = s' := by
      have hval := congrArg Fin.val (hjs.trans hjs'.symm)
      simp only [Layout.point, hs, hs', Bool.toNat_true] at hval
      exact Fin.ext (by omega)
    subst s'
    have hv := card_le_one.mp (hm s)
      (e.symm r).val (mem_filter.mpr ⟨(e.symm r).property, hs⟩)
      (e.symm r').val (mem_filter.mpr ⟨(e.symm r').property, hs'⟩)
    exact e.symm.injective (Subtype.ext hv)
  let rank (v : S) (j : Fin a.width) : Fin a.k := front (P j) (e v)
  let slot (v : Fin a.n) (j : Fin a.width) : ℕ :=
    if h : v ∈ S then j.val * a.k + (rank ⟨v, h⟩ j).val
    else a.clock + v.val * a.width + j.val
  have below (v : Fin a.n) (h : v ∈ S) (j : Fin a.width) : slot v j < a.clock := by
    have hh := row_lt (j := 0) j.isLt (rank ⟨v, h⟩ j).isLt
    have hc : a.width * a.k ≤ a.clock := by
      rw [Nat.mul_comm]
      unfold Layout.clock Layout.limit
      omega
    simp only [slot, dite_eq_left h]
    omega
  have above (v : Fin a.n) (h : v ∉ S) (j : Fin a.width) : a.clock ≤ slot v j := by
    simp only [slot, dite_eq_right h]
    omega
  have hslot : Function.Injective (fun x : Fin a.n × Fin a.width => slot x.1 x.2) := by
    rintro ⟨v, i⟩ ⟨w, j⟩ h
    change slot v i = slot w j at h
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · simp only [slot, dite_eq_left hv, dite_eq_left hw] at h
      obtain ⟨he, hr⟩ := row_injective (rank ⟨v, hv⟩ i).isLt (rank ⟨w, hw⟩ j).isLt h
      cases Fin.ext he
      have hvw := e.injective ((front (P i)).injective (Fin.ext hr))
      exact Prod.ext (congrArg Subtype.val hvw) rfl
    · have := below v hv i
      have := above w hw j
      omega
    · have := below w hw j
      have := above v hv i
      omega
    · simp only [slot, dite_eq_right hv, dite_eq_right hw, Nat.add_assoc] at h
      obtain ⟨he, hi⟩ := row_injective i.isLt j.isLt (Nat.add_left_cancel h)
      exact Prod.ext (Fin.ext he) (Fin.ext hi)
  let t : Task a → ℕ := Sum.elim (fun i => 2 * i.val) (fun p => 2 * slot p.1 p.2 + 1)
  refine ⟨t, ?_, ?_, ?_⟩
  · intro x y h
    cases x <;> cases y
    · simp only [t, Sum.elim_inl] at h
      congr 1
      exact Fin.ext (by omega)
    · simp only [t, Sum.elim_inl, Sum.elim_inr] at h
      omega
    · simp only [t, Sum.elim_inl, Sum.elim_inr] at h
      omega
    · rename_i x y
      change 2 * slot x.1 x.2 + 1 = 2 * slot y.1 y.2 + 1 at h
      exact congrArg Sum.inr (hslot (by change slot x.1 x.2 = slot y.1 y.2; omega))
  · intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        change i.val + 1 = j.val at h
        change 2 * i.val + 2 ≤ 2 * j.val
        omega
      | inr p => exact h.elim
    | inr p =>
      cases y with
      | inl j => exact h.elim
      | inr q =>
        obtain ⟨v, i⟩ := p
        obtain ⟨w, j⟩ := q
        change v = w ∧ i.val + 1 = j.val at h
        obtain ⟨rfl, hij⟩ := h
        change 2 * slot v i + 1 + 2 ≤ 2 * slot v j + 1
        have hs : slot v i < slot v j := by
          by_cases hv : v ∈ S
          · simp only [slot, dite_eq_left hv]
            exact row_lt (by omega) (rank ⟨v, hv⟩ i).isLt
          · simp only [slot, dite_eq_right hv]
            omega
        omega
  · have clockOn (i : Fin a.clock) : OnTime t (.inl i) := le_rfl
    have pointOn (v : Fin a.n) (hv : v ∈ S) (s : Fin a.m) :
        OnTime t (.inr (v, a.point v s)) := by
      unfold OnTime
      rw [deadline_point]
      change 2 * slot v (a.point v s) + 1 + 2 ≤ _
      by_cases hb : a.mark v s = true
      · have hr : (rank ⟨v, hv⟩ (a.point v s)).val = 0 := by
          apply front_zero (unique _)
          exact ⟨s, by simpa, by simp⟩
        simp only [slot, dite_eq_left hv, hr, add_zero, Layout.capacity]
        simp only [Layout.point, hb, Bool.toNat_true]
        rw [Nat.mul_comm (a.entry + 2 * s.val + 1)]
        omega
      · have hr := (rank ⟨v, hv⟩ (a.point v s)).isLt
        have hf : a.mark v s = false := Bool.eq_false_of_not_eq_true hb
        have hmul := Nat.mul_succ a.k (a.entry + 2 * s.val)
        simp only [slot, dite_eq_left hv, Layout.capacity]
        have hj : (a.point v s).val = a.entry + 2 * s.val := by simp [Layout.point, hf]
        conv_lhs => rw [hj, Nat.mul_comm (a.entry + 2 * s.val)]
        rw [hmul]
        omega
    let f (x : S × Fin a.m) : Task a := .inr (x.1.val, a.point x.1.val x.2)
    let g : Fin a.clock ⊕ (S × Fin a.m) → Task a := Sum.elim Sum.inl f
    have hf : Function.Injective f := by
      rintro ⟨v, s⟩ ⟨w, r⟩ h
      obtain ⟨hvw, hsr⟩ := Prod.mk.inj (Sum.inr_injective h)
      cases Subtype.ext hvw
      cases a.point_injective _ hsr
      rfl
    have hg : Function.Injective g := by
      intro x y h
      cases x <;> cases y
      · exact congrArg Sum.inl (Sum.inl_injective h)
      · cases h
      · cases h
      · exact congrArg Sum.inr (hf h)
    have hcount : a.clock + a.k * a.m ≤ (univ.filter (OnTime t)).card := by
      have hh := card_le_card_of_injOn g (s := univ) (t := univ.filter (OnTime t))
        (fun x _ => mem_filter.mpr ⟨mem_univ _, by
          cases x with
          | inl i => exact clockOn i
          | inr p => exact pointOn p.1.val p.1.property p.2⟩) hg.injOn
      simpa [Fintype.card_sum, Fintype.card_prod, hS] using hh
    have hpartition := card_filter_add_card_filter_not (s := (univ : Finset (Task a))) (OnTime t)
    simp only [card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hpartition
    have := a.budget_add ha
    omega

/-! ### Encoding the chains as a scheduling instance -/

private abbrev Index (a : Layout) := Fin (a.clock + a.n * a.width)

private def index (a : Layout) : Task a ≃ Index a :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

private def dates (a : Layout) : List ℕ := List.ofFn fun i => deadline a ((index a).symm i)

private def path (base len : ℕ) : List (ℕ × ℕ) :=
  ((List.range len).filter fun j => j + 1 < len).map fun j => (base + j, base + j + 1)

private def arrows (a : Layout) : List (ℕ × ℕ) :=
  path 0 a.clock ++ (List.range a.n).flatMap fun v => path (a.clock + v * a.width) a.width

private def instanceOf (a : Layout) : TwoProcessorUnitFlowShopChainsTardinessInstance :=
  (dates a, arrows a, a.budget)

private def job (a : Layout) : Task a ≃ Job (instanceOf a) :=
  (index a).trans (finCongr (by simp [instanceOf, dates]))

private theorem job_clock (a : Layout) (j : Fin a.clock) : (job a (.inl j)).val = j.val := rfl

private theorem job_vertex (a : Layout) (v : Fin a.n) (j : Fin a.width) :
    (job a (.inr (v, j))).val = a.clock + v.val * a.width + j.val := by
  change a.clock + (finProdFinEquiv (v, j)).val = _
  rw [finProdFinEquiv_apply_val]
  ac_rfl

private theorem job_due (a : Layout) (j : Task a) :
    dueDate (instanceOf a) (job a j) = deadline a j := by
  let f := fun i => deadline a ((index a).symm i)
  change (List.ofFn f).get ⟨(index a j).val, by simp⟩ = _
  rw [List.get_ofFn]
  change deadline a ((index a).symm (index a j)) = _
  rw [Equiv.symm_apply_apply]

private theorem mem_path (base len : ℕ) (e : ℕ × ℕ) :
    e ∈ path base len ↔ ∃ j, j + 1 < len ∧ e = (base + j, base + j + 1) := by
  simp only [path, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨j, ⟨_, hj⟩, rfl⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, ⟨by omega, hj⟩, rfl⟩

private theorem mem_arrows (a : Layout) (e : ℕ × ℕ) : e ∈ arrows a ↔
    (∃ j, j + 1 < a.clock ∧ e = (j, j + 1)) ∨
      ∃ v < a.n, ∃ j, j + 1 < a.width ∧
        e = (a.clock + v * a.width + j, a.clock + v * a.width + j + 1) := by
  simp [arrows, mem_path]

private theorem arrow_increases (a : Layout) (e : ℕ × ℕ) (h : e ∈ arrows a) :
    e.1 + 1 = e.2 := by
  rcases (mem_arrows a e).mp h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl

private theorem arrow_before (a : Layout) (x y : Task a) :
    Arc (instanceOf a) (job a x) (job a y) ↔ Before x y := by
  have pair (j k : Job (instanceOf a)) :
      ((j.val, k.val) ∈ arrows a) ↔ Arc (instanceOf a) j k := Iff.rfl
  constructor
  · intro h
    rcases (mem_arrows _ _).mp ((pair _ _).mpr h) with ⟨j, hj, he⟩ |
      ⟨v, hv, j, hj, he⟩
    · let p : Fin a.clock := ⟨j, by omega⟩
      let q : Fin a.clock := ⟨j + 1, hj⟩
      have hx : x = .inl p := (job a).injective (Fin.ext (Prod.mk.inj he).1)
      have hy : y = .inl q := (job a).injective (Fin.ext (Prod.mk.inj he).2)
      subst x
      subst y
      rfl
    · let w : Fin a.n := ⟨v, hv⟩
      let p : Fin a.width := ⟨j, by omega⟩
      let q : Fin a.width := ⟨j + 1, hj⟩
      have hx : x = .inr (w, p) := (job a).injective (Fin.ext (by
        rw [job_vertex]; exact (Prod.mk.inj he).1))
      have hy : y = .inr (w, q) := (job a).injective (Fin.ext (by
        rw [job_vertex]; simpa [Nat.add_assoc] using (Prod.mk.inj he).2))
      subst x
      subst y
      exact ⟨rfl, rfl⟩
  · intro h
    apply (pair _ _).mp
    rw [mem_arrows]
    cases x <;> cases y
    · rename_i i j
      change i.val + 1 = j.val at h
      refine Or.inl ⟨i.val, h ▸ j.isLt, ?_⟩
      simp [job_clock, h]
    · exact h.elim
    · exact h.elim
    · rename_i p q
      obtain ⟨v, i⟩ := p
      obtain ⟨w, j⟩ := q
      obtain ⟨rfl, hij⟩ := (show v = w ∧ i.val + 1 = j.val from h)
      refine Or.inr ⟨v.val, v.isLt, i.val, hij ▸ j.isLt, ?_⟩
      simp only [job_vertex, Prod.mk.injEq, true_and]
      omega

private theorem instance_formed (a : Layout) : WellFormed (instanceOf a) := by
  have bound (e : ℕ × ℕ) (he : e ∈ arrows a) : e.2 < a.clock + a.n * a.width := by
    rcases (mem_arrows a e).mp he with ⟨_, hj, rfl⟩ | ⟨v, hv, j, hj, rfl⟩
    · dsimp
      omega
    · have hh := row_lt (j := 0) hv hj
      dsimp
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he
    have hb := bound e he
    have hi := arrow_increases a e he
    simp only [instanceOf, dates, List.length_ofFn]
    omega
  · intro e he f hf h
    have h₁ := arrow_increases a e he
    have h₂ := arrow_increases a f hf
    exact Prod.ext h (by omega)
  · intro e he f hf h
    have h₁ := arrow_increases a e he
    have h₂ := arrow_increases a f hf
    exact Prod.ext (by omega) h
  · intro j hj
    have ht {x y : Job (instanceOf a)} (h : Arc (instanceOf a) x y) : x.val < y.val := by
      have := arrow_increases a (x.val, y.val) h
      omega
    have hz : ∀ {x y}, Relation.TransGen (Arc (instanceOf a)) x y → x.val < y.val := by
      intro x y h
      induction h with
      | single h => exact ht h
      | tail _ h ih => exact ih.trans (ht h)
    exact (lt_irrefl j.val) (hz hj)

open scoped Classical in
private theorem fits_iff_feasible (a : Layout) :
    Fits a ↔ UnitFlowShopChainsLateJobsFeasible (instanceOf a) := by
  have count (t : Task a → ℕ) :
      (univ.filter (fun j => dueDate (instanceOf a) j < (t ((job a).symm j) + 1) + 1)).card =
        (univ.filter (fun j => ¬ OnTime t j)).card := by
    have h : (univ.filter (fun j => ¬ OnTime t j)).map (job a).toEmbedding =
        univ.filter (fun j => dueDate (instanceOf a) j < (t ((job a).symm j) + 1) + 1) := by
      ext j
      simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [(job a).symm_apply_apply, job_due]
        have := Nat.lt_of_not_ge hx
        omega
      · intro hj
        refine ⟨(job a).symm j, ?_, (job a).apply_symm_apply j⟩
        unfold OnTime
        rw [← job_due, (job a).apply_symm_apply]
        omega
    rw [← h, card_map]
  constructor
  · rintro ⟨t, ht, hp, hb⟩
    let σ (m : Fin 2) (j : Job (instanceOf a)) := t ((job a).symm j) + m.val
    refine ⟨σ, ⟨?_, fun j => by simp [σ]⟩, ?_, ?_⟩
    · intro m
      exact ⟨fun x y h => (job a).symm.injective (ht (Nat.add_right_cancel h)),
        fun x y h => Nat.succ_le_of_lt h⟩
    · intro x y h
      obtain ⟨u, rfl⟩ := (job a).surjective x
      obtain ⟨v, rfl⟩ := (job a).surjective y
      have := hp u v ((arrow_before a u v).mp h)
      simp only [σ, Equiv.symm_apply_apply, Fin.val_one, Fin.val_zero, Nat.add_zero]
      omega
    · change (univ.filter (fun j => dueDate (instanceOf a) j <
          (t ((job a).symm j) + 1) + 1)).card ≤ a.budget
      rw [count]
      exact hb
  · rintro ⟨σ, hs, hp, hb⟩
    -- Move each first operation to the slot immediately before its second operation.
    let t (j : Task a) := σ 1 (job a j) - 1
    have he (j : Job (instanceOf a)) : t ((job a).symm j) + 1 = σ 1 j := by
      have hh := hs.2 j
      simp only [t, Equiv.apply_symm_apply]
      omega
    have htime (j : Task a) : t j + 1 = σ 1 (job a j) := by simpa using he (job a j)
    refine ⟨t, ?_, ?_, ?_⟩
    · intro u v h
      apply (job a).injective ((hs.1 1).1 ?_)
      rw [← htime u, ← htime v, h]
    · intro u v hu
      have hh := hp _ _ ((arrow_before a u v).mpr hu)
      have hlag := hs.2 (job a v)
      rw [← htime u] at hh
      rw [← htime v] at hlag
      omega
    · rw [← count]
      simp only [he]
      exact hb

/-! ### Polynomial-time list generation -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyLengthLe polySize)
open Polynomial (C X)

open Karp Turing Function TM2Program in
private theorem polyNatLength : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  let c := UnaryNat.component false
  apply Host.isPolyTime_reduction (c := c) (cX := EmitSS.K.A) (cO := EmitSS.K.O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (C 710 * X + C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨w, U, hr, ho, _⟩ := UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  refine ⟨w, U, by simpa [c, S] using hr, ?_⟩
  change U .O = List.map id (encodeNat x.length)
  simpa using ho

private def pushIndex (l : Bits) (j : ℕ) : Bits := delimit (List.replicate j false) ++ l

-- The step charges the new frame to the padding freed by consuming one counter bit.
private noncomputable def tabState (p : Polynomial ℕ) (l fuel idx out : Bits) : Bits :=
  delimit l ++ (delimit fuel ++ (delimit idx ++ (delimit out ++
    List.replicate ((C 2 * X * p).eval (l.length + 1 + 3 * fuel.length + 2 * idx.length))
      false)))

private theorem polyTabState (p : Polynomial ℕ) {l fuel idx out : Bits → Bits}
    (hl : IsPolyTime l) (hf : IsPolyTime fuel) (hi : IsPolyTime idx) (ho : IsPolyTime out) :
    IsPolyTime (fun x => tabState p (l x) (fuel x) (idx x) (out x)) := by
  have hx := polyAppend (polyAppend hl (polyConst [false]))
    (polyAppend (polyAppend hf (polyAppend hf hf)) (polyAppend hi hi))
  have hp := hx.comp (polySize (C 2 * X * p))
  have hpad : IsPolyTime (fun x =>
      List.replicate ((C 2 * X * p).eval
        ((l x).length + 1 + 3 * (fuel x).length + 2 * (idx x).length)) false) := by
    convert hp using 1
    funext x
    simp only [Function.comp_apply, List.length_append, List.length_singleton]
    rw [show (l x).length + 1 + 3 * (fuel x).length + 2 * (idx x).length =
      (l x).length + 1 + ((fuel x).length + ((fuel x).length + (fuel x).length) +
        ((idx x).length + (idx x).length)) by omega]
  exact polyPack hl (polyPack hf (polyPack hi (polyPack ho hpad)))

private noncomputable def tabStep (p : Polynomial ℕ) (g : Bits → Bits) (x : Bits) : Bits :=
  let l := firstFrame x
  let z := afterFrame x
  let fuel := firstFrame z
  let z := afterFrame z
  let idx := firstFrame z
  let out := firstFrame (afterFrame z)
  let y := tabState p l fuel.tail (false :: idx) (out ++ g (delimit idx ++ l))
  if fuel.isEmpty then x else if decide (y.length ≤ x.length) then y else x

private theorem polyTabStep (p : Polynomial ℕ) {g : Bits → Bits} (hg : IsPolyTime g) :
    IsPolyTime (tabStep p g) := by
  have hf := polyAfterFrame.comp polyFirstFrame
  have hi := polyAfterFrame.comp hf
  have ho := polyAfterFrame.comp hi
  have hy := polyTabState p polyFirstFrame (hf.comp polyTail)
    (polyAppend (polyConst [false]) hi)
    (polyAppend ho ((polyPack hi polyFirstFrame).comp hg))
  have hid := isPolyTime_id (α := Bits)
  exact polyIte (hf.comp polyIsEmpty) hid
    (polyIte ((polyPair hid hy).comp polyLengthLe) hy hid)

private theorem tabStep_cons (p : Polynomial ℕ) (g : Bits → Bits)
    (hg : ∀ x, (g x).length ≤ p.eval x.length) (l fuel idx out : Bits) (b : Bool) :
    tabStep p g (tabState p l (b :: fuel) idx out) =
      tabState p l fuel (false :: idx) (out ++ g (delimit idx ++ l)) := by
  have mono : Monotone (fun n => p.eval n) := fun _ _ h => TM2Composition.eval_mono p h
  let n := l.length + 1 + 3 * fuel.length + 2 * idx.length + 2
  have h₁ : (delimit idx ++ l).length ≤ n + 1 := by
    simp only [n, List.length_append, length_delimit]
    omega
  have hs : (g (delimit idx ++ l)).length ≤ p.eval (n + 1) :=
    (hg (delimit idx ++ l)).trans (mono h₁)
  have ht : 2 * n * p.eval n ≤ 2 * n * p.eval (n + 1) :=
    Nat.mul_le_mul_left (2 * n) (mono (Nat.le_succ n))
  simp only [tabStep, tabState, firstFrame_delimit, afterFrame_delimit,
    List.isEmpty_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte]
  apply ite_eq_left
  simp only [List.length_append, length_delimit, List.length_cons, List.length_replicate,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, decide_eq_true_eq]
  have he : l.length + 1 + 3 * (fuel.length + 1) + 2 * idx.length = n + 1 := by dsimp [n]; omega
  have he' : l.length + 1 + 3 * fuel.length + 2 * (idx.length + 1) = n := by
    dsimp [n]
    omega
  rw [he, he', Nat.mul_add 2 n 1, Nat.mul_one, Nat.add_mul]
  omega

private theorem bitEncode_flatMap {α : Type} [BitstringEncoding α]
    (l : List ℕ) (f : ℕ → List α) :
    bitEncode (l.flatMap f) = l.flatMap (fun j => bitEncode (f j)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h (a b : List α) : bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
      simp only [bitEncode_eq_flatMap, List.flatMap_append]
    simp only [List.flatMap_cons, h, ih]

private theorem tab_run (p : Polynomial ℕ) (g : Bits → Bits)
    (hg : ∀ x, (g x).length ≤ p.eval x.length) (l fuel out : Bits) (i t : ℕ)
    (ht : fuel.length ≤ t) :
    (tabStep p g)^[t] (tabState p l fuel (List.replicate i false) out) =
      tabState p l [] (List.replicate (i + fuel.length) false)
        (out ++ (List.range' i fuel.length).flatMap (fun j => g (pushIndex l j))) := by
  induction fuel generalizing i t out with
  | nil =>
    rw [Function.iterate_fixed (f := tabStep p g)]
    · simp
    · simp [tabStep, tabState]
  | cons b fuel ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      rw [Function.iterate_succ_apply, tabStep_cons p g hg]
      have hlen : fuel.length ≤ t := by simpa using ht
      rw [← List.replicate_succ]
      rw [show delimit (List.replicate i false) ++ l = pushIndex l i from rfl]
      rw [ih (out ++ g (pushIndex l i)) (i + 1) t hlen]
      simp only [List.length_cons, List.range'_succ, List.flatMap_cons, List.append_assoc]
      congr 2
      omega

private def Emits {α : Type} [BitstringEncoding α] (f : Bits → α) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ x, g x = bitEncode (f x)

private theorem Emits.pull {α : Type} [BitstringEncoding α] {f : Bits → α} (hf : Emits f)
    {g : Bits → Bits} (hg : IsPolyTime g) : Emits (fun x => f (g x)) := by
  obtain ⟨w, hw, he⟩ := hf
  exact ⟨w ∘ g, hg.comp hw, fun x => he (g x)⟩

private theorem Emits.const {α : Type} [BitstringEncoding α] (a : α) :
    Emits (fun _ => a) := ⟨_, polyConst (bitEncode a), fun _ => rfl⟩

private theorem Emits.length {f : Bits → Bits} (hf : IsPolyTime f) :
    Emits (fun x => (f x).length) :=
  ⟨_, hf.comp polyNatLength, fun _ => rfl⟩

private theorem Emits.add {a b : Bits → ℕ} (ha : Emits a) (hb : Emits b) :
    Emits (fun x => a x + b x) := by
  obtain ⟨f, hf, he⟩ := ha
  obtain ⟨g, hg, hg'⟩ := hb
  refine ⟨_, polyEncodeAdd hf hg, fun x => ?_⟩
  rw [he, hg']
  simp [BinaryNatEncoding.bitEncode_nat]

private theorem Emits.mul {a b : Bits → ℕ} (ha : Emits a) (hb : Emits b) :
    Emits (fun x => a x * b x) := by
  obtain ⟨f, hf, he⟩ := ha
  obtain ⟨g, hg, hg'⟩ := hb
  refine ⟨_, polyEncodeMul hf hg, fun x => ?_⟩
  rw [he, hg']
  simp [BinaryNatEncoding.bitEncode_nat]

private theorem Emits.lt {a b : Bits → ℕ} (ha : Emits a) (hb : Emits b) :
    IsPolyTime (fun x => decide (a x < b x)) := by
  obtain ⟨f, hf, he⟩ := ha
  obtain ⟨g, hg, hg'⟩ := hb
  convert polyNatLt hf hg using 1
  funext x
  rw [he, hg']
  simp [BinaryNatEncoding.bitEncode_nat]

private theorem Emits.ite {α : Type} [BitstringEncoding α] {a b : Bits → α} {q : Bits → Bool}
    (hq : IsPolyTime q) (ha : Emits a) (hb : Emits b) :
    Emits (fun x => if q x then a x else b x) := by
  obtain ⟨f, hf, he⟩ := ha
  obtain ⟨g, hg, hg'⟩ := hb
  refine ⟨_, polyIte hq hf hg, fun x => ?_⟩
  cases h : q x <;> simp [h, he, hg']

private theorem Emits.pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {a : Bits → α} {b : Bits → β} (ha : Emits a) (hb : Emits b) :
    Emits (fun x => (a x, b x)) := by
  obtain ⟨f, hf, he⟩ := ha
  obtain ⟨g, hg, hg'⟩ := hb
  exact ⟨_, polyPack hf hg, fun x => by rw [he, hg']; rfl⟩

private theorem Emits.cons {α : Type} [BitstringEncoding α] {a : Bits → α} {b : Bits → List α}
    (ha : Emits a) (hb : Emits b) : Emits (fun x => a x :: b x) := by
  obtain ⟨f, hf, he⟩ := ha
  obtain ⟨g, hg, hg'⟩ := hb
  exact ⟨_, polyPack hf hg, fun x => by rw [he, hg', bitEncode_cons]⟩

private theorem Emits.append {α : Type} [BitstringEncoding α] {a b : Bits → List α}
    (ha : Emits a) (hb : Emits b) : Emits (fun x => a x ++ b x) := by
  obtain ⟨f, hf, he⟩ := ha
  obtain ⟨g, hg, hg'⟩ := hb
  exact ⟨_, polyAppend hf hg, fun x => by simp [he, hg', bitEncode_eq_flatMap]⟩

private theorem Emits.tab {α : Type} [BitstringEncoding α] {f : Bits → List α}
    {count : Bits → ℕ} (hc : Emits count) (hf : Emits f) (q : Polynomial ℕ)
    (hb : ∀ x, count x ≤ q.eval x.length) :
    Emits (fun x => (List.range (count x)).flatMap (fun i => f (pushIndex x i))) := by
  let f' (x : Bits) := if decide ((firstFrame x).length < count (afterFrame x)) then f x else []
  have hf' : Emits f' :=
    .ite ((Emits.length polyFirstFrame).lt (hc.pull polyAfterFrame)) hf (.const [])
  obtain ⟨g, hg, hge⟩ := hf'
  obtain ⟨p, hp⟩ := hg.length_bound
  let start (x : Bits) := tabState p x (List.replicate (q.eval x.length) false) [] []
  have hstart : IsPolyTime start :=
    polyTabState p (isPolyTime_id (α := Bits)) (polySize q) (polyConst []) (polyConst [])
  have hi := (polyTabStep p hg).iterate 0 (fun z => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold tabStep
    dsimp only
    split
    · omega
    · split
      · rename_i _ h
        simp only [decide_eq_true_eq] at h
        omega
      · omega)
  let finish := afterFrame ∘ afterFrame ∘ afterFrame
  have hfinish : IsPolyTime finish := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  refine ⟨_, (hstart.comp hi).comp (hfinish.comp polyFirstFrame), fun x => ?_⟩
  have hlen : (List.replicate (q.eval x.length) false).length ≤
      (bitEncode (start x)).length + 1 := by
    simp only [start, tabState, length_bitEncode_bits, List.length_append, length_delimit,
      List.length_replicate]
    omega
  simp only [Function.comp_apply]
  change firstFrame (finish ((tabStep p g)^[(bitEncode (start x)).length + 1] (start x))) = _
  have hrun := tab_run p g hp x _ [] 0 _ hlen
  change (tabStep p g)^[_] (start x) = _ at hrun
  rw [hrun]
  simp only [finish, tabState, Function.comp_apply, afterFrame_delimit, firstFrame_delimit,
    List.nil_append, List.length_replicate, ← List.range_eq_range', hge, bitEncode_flatMap]
  have hr : List.range (q.eval x.length) =
      List.range (count x) ++ List.range' (count x) (q.eval x.length - count x) := by
    simpa [List.range_eq_range', Nat.add_sub_of_le (hb x)] using
      (List.range'_append_1 (s := 0) (m := count x) (n := q.eval x.length - count x)).symm
  rw [hr, List.flatMap_append]
  have hx (i : ℕ) : f' (pushIndex x i) = if i < count x then f (pushIndex x i) else [] := by
    simp [f', pushIndex]
  have hl : ∀ i ∈ List.range (count x), bitEncode (f' (pushIndex x i)) =
      bitEncode (f (pushIndex x i)) := by
    intro i hi
    rw [hx, ite_eq_left (List.mem_range.mp hi)]
  have hr' : ∀ i ∈ List.range' (count x) (q.eval x.length - count x),
      bitEncode (f' (pushIndex x i)) = [] := by
    intro i hi
    rw [hx, ite_eq_right (Nat.not_lt_of_ge (List.mem_range'_1.mp hi).1)]
    rfl
  rw [List.flatMap_congr hl]
  have hz : (List.range' (count x) (q.eval x.length - count x)).flatMap
      (fun i => bitEncode (f' (pushIndex x i))) = [] := List.flatMap_eq_nil_iff.mpr hr'
  rw [hz, List.append_nil]

private def vertexCount (x : Bits) : ℕ := (firstFrame (afterFrame x)).length

private def targetSize (x : Bits) : ℕ := (firstFrame x).length

private def spareCount (x : Bits) : ℕ := (firstFrame (afterFrame (afterFrame x))).length

private def edges (x : Bits) : Bits := afterFrame (afterFrame (afterFrame x))

private def conflict (x : Bits) (v s : ℕ) : Bool :=
  let p := frameAt (encodeNat s) (edges x)
  frameLt (encodeNat s) (edges x) &&
    (decide (v = decodeNat (firstFrame p)) || decide (v = decodeNat (afterFrame p)))

private def layout (x : Bits) : Layout where
  n := vertexCount x
  k := targetSize x
  m := (edges x).length + 1
  spare := spareCount x
  mark v s := conflict x v.val s.val

private theorem polyEdges : IsPolyTime edges :=
  (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame

private theorem emitsEntry : Emits (fun x => (layout x).entry) :=
  ((Emits.length polyFirstFrame).mul
    ((Emits.const 2).mul ((Emits.length polyEdges).add (.const 1)))).add (.const 2)

private theorem emitsWidth : Emits (fun x => (layout x).width) :=
  emitsEntry.add ((Emits.const 2).mul ((Emits.length polyEdges).add (.const 1)))

private theorem emitsBudget : Emits (fun x => (layout x).budget) :=
  ((Emits.length (polyAfterFrame.comp polyFirstFrame)).mul
    (emitsEntry.add ((Emits.length polyEdges).add (.const 1)))).add
      ((Emits.length (polyAfterFrame.comp (polyAfterFrame.comp polyFirstFrame))).mul
        ((Emits.length polyEdges).add (.const 1)))

private theorem emitsClock : Emits (fun x => (layout x).clock) :=
  ((((Emits.length polyFirstFrame).mul emitsWidth).add (.const 1)).add emitsBudget).add
    (.const 1)

private theorem length_firstFrame_le (x : Bits) : (firstFrame x).length ≤ x.length := by
  have := length_frames x
  omega

private theorem powers_bound {N : ℕ} (hN : 2 ≤ N) :
    N ≤ N ^ 4 ∧ N ^ 2 ≤ N ^ 4 ∧ N ^ 3 ≤ N ^ 4 := by
  have hp : 0 < N := by omega
  refine ⟨?_, Nat.pow_le_pow_right hp (by decide), Nat.pow_le_pow_right hp (by decide)⟩
  simpa using Nat.pow_le_pow_right hp (i := 1) (j := 4) (by decide)

private theorem layout_bounds (x : Bits) :
    (layout x).n ≤ x.length + 2 ∧
      (layout x).m ≤ x.length + 2 ∧ (layout x).width ≤
        10 * (x.length + 2) ^ 4 ∧ (layout x).clock ≤ 10 * (x.length + 2) ^ 4 := by
  let N := x.length + 2
  let a := layout x
  have h₁ := length_afterFrame_le x
  have h₂ := length_afterFrame_le (afterFrame x)
  have h₃ := length_afterFrame_le (afterFrame (afterFrame x))
  have hn : a.n ≤ N := by
    have := length_firstFrame_le (afterFrame x)
    dsimp [a, layout, vertexCount, N]
    omega
  have hk : a.k ≤ N := by
    have := length_firstFrame_le x
    dsimp [a, layout, targetSize, N]
    omega
  have hs : a.spare ≤ N := by
    have := length_firstFrame_le (afterFrame (afterFrame x))
    dsimp [a, layout, spareCount, N]
    omega
  have hm : a.m ≤ N := by dsimp [a, layout, edges, N]; omega
  have hN : 2 ≤ N := by dsimp [N]; omega
  have he : a.entry ≤ 2 * N ^ 2 + 2 := by
    unfold Layout.entry
    have h := Nat.mul_le_mul hk (Nat.mul_le_mul_left 2 hm)
    nlinarith
  have hw : a.width ≤ 2 * N ^ 2 + 2 + 2 * N := by
    unfold Layout.width
    omega
  have hlim := Nat.mul_le_mul hk hw
  have hb₁ := Nat.mul_le_mul hn (Nat.add_le_add he hm)
  have hb₂ := Nat.mul_le_mul hs hm
  refine ⟨hn, hm, ?_, ?_⟩
  · change a.width ≤ 10 * N ^ 4
    obtain ⟨h₁, h₂, _⟩ := powers_bound hN
    omega
  · change a.k * a.width + 1 + (a.n * (a.entry + a.m) + a.spare * a.m) + 1 ≤ 10 * N ^ 4
    obtain ⟨hf, hg, hh⟩ := powers_bound hN
    nlinarith only [hlim, hb₁, hb₂, hf, hg, hh, hN]

private noncomputable abbrev outputBound : Polynomial ℕ := C 10 * (X + C 2) ^ 4

private theorem bound_m (x : Bits) : (layout x).m ≤ outputBound.eval x.length := by
  have h := (layout_bounds x).2.1
  simp only [outputBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X]
  let N := x.length + 2
  change (layout x).m ≤ 10 * N ^ 4
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hpow := (powers_bound hN).1
  omega

private theorem bound_entry (x : Bits) : (layout x).entry ≤ outputBound.eval x.length :=
  (Nat.le_add_right (layout x).entry (2 * (layout x).m)).trans (by
    simpa [outputBound] using (layout_bounds x).2.2.1)

private theorem bound_n (x : Bits) : (layout x).n ≤ outputBound.eval x.length := by
  have h := (layout_bounds x).1
  let N := x.length + 2
  change (layout x).n ≤ N at h
  have hN : 2 ≤ N := by dsimp [N]; omega
  simp only [outputBound, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X]
  change (layout x).n ≤ 10 * N ^ 4
  have hpow := (powers_bound hN).1
  omega

private theorem bound_width (x : Bits) : (layout x).width ≤ outputBound.eval x.length := by
  simpa [outputBound] using (layout_bounds x).2.2.1

private theorem bound_clock (x : Bits) : (layout x).clock ≤ outputBound.eval x.length := by
  simpa [outputBound] using (layout_bounds x).2.2.2

private def ind (x : Bits) : ℕ := (firstFrame x).length

private theorem ind_push (x : Bits) (i : ℕ) : ind (pushIndex x i) = i := by
  simp [ind, pushIndex]

private theorem pop_push (x : Bits) (i : ℕ) : afterFrame (pushIndex x i) = x := by
  simp [pushIndex]

private theorem polyConflict : IsPolyTime (fun x =>
    conflict (afterFrame (afterFrame x)) (ind (afterFrame x)) (ind x)) := by
  have hs : IsPolyTime (fun x => encodeNat (ind x)) := polyFirstFrame.comp polyNatLength
  have hv : IsPolyTime (fun x => encodeNat (ind (afterFrame x))) := polyAfterFrame.comp hs
  have he := (polyAfterFrame.comp polyAfterFrame).comp polyEdges
  have hp := polyFrameAt hs he
  have h₁ := polyNatEq hv (hp.comp polyFirstFrame)
  have h₂ := polyNatEq hv (hp.comp polyAfterFrame)
  simpa only [Function.comp_apply, decode_encodeNat, conflict] using
    (polyFrameLt hs he).combine Bool.and (h₁.combine Bool.or h₂)

private def stageDates (a : Layout) (s : ℕ) (b : Bool) : List ℕ :=
  let d := 2 * (a.k * (a.entry + 2 * s + 1) + 1) + 1
  if b then [0, d] else [d, 0]

private def vertexDates (x : Bits) (v : ℕ) : List ℕ :=
  List.replicate (layout x).entry 0 ++ (List.range (layout x).m).flatMap
    (fun s => stageDates (layout x) s (conflict x v s))

private theorem emitsVertexDates : Emits (fun x => vertexDates (afterFrame x) (ind x)) := by
  have base := (Emits.tab emitsEntry (Emits.const ([0] : List ℕ)) outputBound bound_entry)
    |>.pull polyAfterFrame
  have hbase : Emits (fun x => List.replicate (layout (afterFrame x)).entry 0) := by
    have hrep (n : ℕ) : (List.range n).flatMap (fun _ => [0]) = List.replicate n 0 := by
      rw [← List.map_eq_flatMap, List.map_const', List.length_range]
    simpa only [hrep] using base
  have hcnt : Emits (fun x => (layout (afterFrame x)).m) :=
    ((Emits.length polyEdges).add (.const 1)).pull polyAfterFrame
  have hbnd (x : Bits) : (layout (afterFrame x)).m ≤ outputBound.eval x.length :=
    (bound_m _).trans (TM2Composition.eval_mono _ (length_afterFrame_le x))
  have hindex : Emits (fun x => ind x) := Emits.length polyFirstFrame
  have hk : Emits (fun x => (layout (afterFrame (afterFrame x))).k) :=
    hindex.pull (polyAfterFrame.comp polyAfterFrame)
  have he := emitsEntry.pull (polyAfterFrame.comp polyAfterFrame)
  have hcapacity := (hk.mul ((he.add ((Emits.const 2).mul hindex)).add (.const 1))).add (.const 1)
  have hd := ((Emits.const 2).mul hcapacity).add (.const 1)
  have hc := Emits.const ([] : List ℕ)
  have h0 := Emits.const (0 : ℕ)
  have hstage := Emits.ite polyConflict (h0.cons (hd.cons hc)) (hd.cons (h0.cons hc))
  have hstages := Emits.tab hcnt hstage outputBound hbnd
  have hh := hbase.append hstages
  simpa only [vertexDates, ind_push, pop_push, stageDates, Function.comp_apply] using hh

private theorem emitsDatesList : Emits (fun x =>
    (List.range (layout x).clock).map (fun i => 2 * i + 2) ++
      (List.range (layout x).n).flatMap (vertexDates x)) := by
  have hi : Emits ind := Emits.length polyFirstFrame
  have hd := ((Emits.const 2).mul hi).add (.const 2)
  have hclock := Emits.tab emitsClock (hd.cons (.const [])) outputBound bound_clock
  have hvertices := Emits.tab (Emits.length (polyAfterFrame.comp polyFirstFrame))
    emitsVertexDates outputBound bound_n
  have hclock' : Emits (fun x => (List.range (layout x).clock).map (fun i => 2 * i + 2)) := by
    simpa only [ind_push, ← List.map_eq_flatMap] using hclock
  simpa only [layout, vertexCount, Function.comp_apply, ind_push, pop_push] using
    hclock'.append hvertices

private theorem mapRange_ofFn {α : Type} {n : ℕ} (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  simp [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map, Function.comp_def]

private theorem vertexDates_eq (x : Bits) (v : Fin (layout x).n) :
    vertexDates x v.val = List.ofFn (fun i : Fin (layout x).width =>
      deadline (layout x) (.inr (v, i))) := by
  let a := layout x
  unfold vertexDates
  change _ = List.ofFn (fun i : Fin (a.entry + 2 * a.m) => deadline a (.inr (v, i)))
  rw [List.ofFn_add]
  congr 1
  · rw [← List.ofFn_const]
    congr 1
    funext i
    simp [deadline]
  · apply Eq.symm
    rw [List.ofFn_congr (Nat.mul_comm 2 a.m), List.ofFn_mul]
    simp only [List.flatMap_def, mapRange_ofFn]
    congr 1
    congr 1
    funext s
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    change [deadline a (.inr (v, ⟨a.entry + (s.val * 2 + 0), _⟩)),
      deadline a (.inr (v, ⟨a.entry + (s.val * 2 + 1), _⟩))] =
      stageDates a s.val (a.mark v s)
    have hdiv : (s.val * 2 + 1) / 2 = s.val := by omega
    cases hh : a.mark v s <;>
      simp [deadline, stageDates, Layout.point, Layout.capacity, hdiv,
        hh, Nat.mul_comm 2 s.val, Nat.add_assoc]

private theorem emitsDates : Emits (fun x => dates (layout x)) := by
  convert emitsDatesList using 1
  funext x
  let a := layout x
  change dates a = _
  unfold dates
  rw [List.ofFn_add, List.ofFn_mul]
  simp only [mapRange_ofFn, List.flatMap_def]
  congr 1
  · congr 1
    funext i
    have hi : i.castLE (Nat.le_add_right a.clock (a.n * a.width)) =
        index a (.inl i) := rfl
    rw [hi, Equiv.symm_apply_apply]
    rfl
  · congr 1
    congr 1
    funext v
    rw [vertexDates_eq]
    congr 1
    funext j
    have hj : Fin.natAdd a.clock ⟨v.val * a.width + j.val,
        by simpa using row_lt (j := 0) v.isLt j.isLt⟩ =
        index a (.inr (v, j)) := by
      apply Fin.ext
      simp [index, finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
    rw [hj, Equiv.symm_apply_apply]

private theorem emitsPath {base len : Bits → ℕ} (hb : Emits base) (hl : Emits len)
    (hlb : ∀ x, len x ≤ outputBound.eval x.length) :
    Emits (fun x => path (base x) (len x)) := by
  have hi : Emits ind := Emits.length polyFirstFrame
  have hj := hi.add (.const 1)
  have hfirst := (hb.pull polyAfterFrame).add hi
  have hsecond := hfirst.add (.const 1)
  have hrow := Emits.ite (hj.lt (hl.pull polyAfterFrame))
    ((hfirst.pair hsecond).cons (.const [])) (.const [])
  have h := Emits.tab hl hrow outputBound hlb
  convert h using 1
  funext x
  simp only [path, ind_push, pop_push]
  generalize List.range (len x) = js
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases hj : j + 1 < len x <;> simp [hj, ih]

private theorem emitsArrows : Emits (fun x => arrows (layout x)) := by
  have hclock := emitsPath (.const 0) emitsClock bound_clock
  have base := (emitsClock.pull polyAfterFrame).add
    ((show Emits ind from Emits.length polyFirstFrame).mul (emitsWidth.pull polyAfterFrame))
  have hwidth := emitsWidth.pull polyAfterFrame
  have hbnd (x : Bits) : (layout (afterFrame x)).width ≤ outputBound.eval x.length :=
    (bound_width _).trans (TM2Composition.eval_mono _ (length_afterFrame_le x))
  have hn : Emits (fun x => (layout x).n) := Emits.length (polyAfterFrame.comp polyFirstFrame)
  have hvertices := Emits.tab hn (emitsPath base hwidth hbnd) outputBound bound_n
  simpa only [arrows, ind_push, pop_push] using hclock.append hvertices

private theorem emitsInstance : Emits (fun x => instanceOf (layout x)) :=
  emitsDates.pair (emitsArrows.pair emitsBudget)

/-! ### From CLIQUE to the chain instance -/

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (edgesOfBits cliqueToDensest)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

private def unaryStep (keepHead : Bool) (active b : Bool) : Bool × Bits :=
  if active then (b, if keepHead && b then [true] else [])
  else (false, if keepHead then [] else [b])

private def unary (keepHead : Bool) : Bits → Bits := scan (unaryStep keepHead) (fun _ => []) true

private theorem polyUnary (keepHead : Bool) : IsPolyTime (unary keepHead) := polyScan _ _ _

private theorem unary_replicate (keepHead : Bool) (n : ℕ) (rest : Bits) :
    unary keepHead (List.replicate n true ++ false :: rest) =
      if keepHead then List.replicate n true else rest := by
  have done (s : Bits) : scan (unaryStep keepHead) (fun _ => []) false s =
      if keepHead then [] else s := by
    induction s with
    | nil => cases keepHead <;> rfl
    | cons a s ih => cases keepHead <;> simp [scan, unaryStep, ih]
  induction n with
  | zero => simpa [unary, scan, unaryStep] using done rest
  | succ n ih =>
    rw [List.replicate_succ]
    cases keepHead
    · exact ih
    · exact congrArg (true :: ·) ih

private def complement (x : Bits) : Bits := cliqueToDensest (flipKG x)

private theorem polyComplement : IsPolyTime complement :=
  isPolyTime_flipKG.comp isPolyTime_cliqueToDensest

private def context (x : Bits) : Bits :=
  delimit (unary true x) ++ (delimit (unary true (unary false x)) ++
    (delimit (unary true (isToVc x)) ++ firstFrame (afterFrame (complement x))))

private theorem polyContext : IsPolyTime context :=
  polyPack (polyUnary true) (polyPack ((polyUnary false).comp (polyUnary true))
    (polyPack (isPolyTime_isToVc.comp (polyUnary true))
      (polyComplement.comp (polyAfterFrame.comp polyFirstFrame))))

private def goodInput (x : Bits) : Bool :=
  !(cliqueToDensest x).isEmpty &&
    decide ((unary true x).length ≤ (unary true (unary false x)).length)

private theorem polyGoodInput : IsPolyTime goodInput :=
  (polyNotB (isPolyTime_cliqueToDensest.comp polyIsEmpty)).combine Bool.and
    ((polyPair ((polyUnary false).comp (polyUnary true)) (polyUnary true)).comp polyLengthLe)

private theorem no_instance : unitFlowShopChainsLateJobsDec [] = false := rfl

private theorem complement_encode (k n : ℕ) (bits : Bits) :
    complement (encodeKG k n bits) =
      if bits.length = (pairs n).length then
        bitEncode (n, edgesOfBits n (bits.map not), k, k.choose 2) else [] := by
  simp [complement, flipKG, cliqueToDensest]

private theorem good_encode (k n : ℕ) (bits : Bits) :
    goodInput (encodeKG k n bits) = true ↔ bits.length = (pairs n).length ∧ k ≤ n := by
  unfold goodInput
  simp only [cliqueToDensest, decodeKG_encodeKG]
  simp only [encodeKG, unary_replicate, Bool.false_eq_true, ↓reduceIte, List.length_replicate]
  split
  · have hempty : (bitEncode (n, edgesOfBits n bits, k, k.choose 2)).isEmpty = false := by
      change (delimit (encodeNat n) ++
        bitEncode (edgesOfBits n bits, k, k.choose 2)).isEmpty = false
      cases encodeNat n <;> rfl
    simp [*]
  · simp [*]

private theorem good_reject {x : Bits} (h : decodeKG x = none) : goodInput x = false := by
  simp [goodInput, cliqueToDensest, h]

private theorem context_encode (k n : ℕ) (bits : Bits)
    (hk : k ≤ n) (hb : bits.length = (pairs n).length) :
    context (encodeKG k n bits) = delimit (List.replicate k true) ++
      (delimit (List.replicate n true) ++
      (delimit (List.replicate (n - k) true) ++ bitEncode (edgesOfBits n (bits.map not)))) := by
  unfold context
  rw [complement_encode, ite_eq_left hb]
  rw [show isToVc (encodeKG k n bits) = encodeKG (n - k) n bits by simp [isToVc, hk]]
  simp only [encodeKG, unary_replicate, Bool.false_eq_true, ↓reduceIte]
  change _ ++ (_ ++ (_ ++ firstFrame (afterFrame (delimit (encodeNat n) ++
    (delimit (bitEncode (edgesOfBits n (bits.map not))) ++
      (delimit (encodeNat k) ++ encodeNat (k.choose 2))))))) = _
  simp only [afterFrame_delimit, firstFrame_delimit]

private theorem mark_iff {x : Bits} {es : List (ℕ × ℕ)} (h : edges x = bitEncode es) (v s : ℕ) :
    conflict x v s = true ↔ ∃ hs : s < es.length, v = es[s].1 ∨ v = es[s].2 := by
  have hd : bitDecode (α := List (ℕ × ℕ)) (edges x) = some es := by simp [h]
  simp only [conflict]
  rw [frameLt_decode hd, decode_encodeNat]
  by_cases hs : s < es.length
  · have hget := frameAt_decode hd (j := encodeNat s) (by simpa using hs)
    have hget' : bitDecode (α := ℕ × ℕ) (frameAt (encodeNat s) (edges x)) = some es[s] := by
      simpa only [decode_encodeNat] using hget
    obtain ⟨h₁, h₂⟩ := decode_pair_fields hget'
    change some (decodeNat _) = _ at h₁ h₂
    rw [show decodeNat (firstFrame (frameAt (encodeNat s) (edges x))) = es[s].1 from
      Option.some.inj h₁, show decodeNat (afterFrame (frameAt (encodeNat s) (edges x))) =
        es[s].2 from Option.some.inj h₂]
    simp [hs]
  · simp [hs]

private theorem edgeEntry {n : ℕ} {bits : Bits} {e : ℕ × ℕ}
    (hb : bits.length = (pairs n).length) (h : e ∈ edgesOfBits n (bits.map not)) :
    e.1 < e.2 ∧ e.2 < n ∧ adjBits n bits e.1 e.2 = false := by
  rw [edgesOfBits, markedEdges, List.mem_filterMap] at h
  obtain ⟨⟨p, b⟩, hp, hh⟩ := h
  cases b with
  | false => exact False.elim (by cases hh)
  | true =>
    have he : p = e := Option.some.inj hh
    subst p
    have hm := mem_pairs.mp (List.of_mem_zip hp).1
    have hk : (((pairs n).zip (bits.map not)).map Prod.fst).Nodup := by
      rw [List.map_fst_zip (by simp [hb])]
      exact pairs_nodup n
    have hadj : adjBits n (bits.map not) e.1 e.2 = true := by
      rw [adjBits, min_eq_left hm.1.le, max_eq_right hm.1.le, KGVerify.lookup_of_mem hk hp]
      rfl
    rw [adjBits_map_not hb hm.1.ne (hm.1.trans hm.2) hm.2] at hadj
    exact ⟨hm.1, hm.2, by simpa using hadj⟩

private theorem nonedge_in {n u v : ℕ} {bits : Bits}
    (hb : bits.length = (pairs n).length) (huv : u < v) (hv : v < n)
    (h : adjBits n bits u v = false) : (u, v) ∈ edgesOfBits n (bits.map not) := by
  let ps := (pairs n).zip (bits.map not)
  have hk : ps.map Prod.fst = pairs n := List.map_fst_zip (by simp [hb])
  have hp : (u, v) ∈ ps.map Prod.fst := by rw [hk]; exact mem_pairs.mpr ⟨huv, hv⟩
  obtain ⟨⟨p, b⟩, he, rfl : p = (u, v)⟩ := List.mem_map.mp hp
  have hlook := KGVerify.lookup_of_mem (by rw [hk]; exact pairs_nodup n) he
  have hadj := adjBits_map_not hb huv.ne (huv.trans hv) hv
  rw [adjBits, min_eq_left huv.le, max_eq_right huv.le, hlook] at hadj
  change b = !(adjBits n bits u v) at hadj
  rw [h] at hadj
  rw [edgesOfBits, markedEdges, List.mem_filterMap]
  exact ⟨_, he, by simp [hadj]⟩

open scoped Classical in
private theorem graph_fits {x : Bits} {k n : ℕ} {bits : Bits}
    (hb : bits.length = (pairs n).length)
    (hx : x = delimit (List.replicate k true) ++ (delimit (List.replicate n true) ++
      (delimit (List.replicate (n - k) true) ++ bitEncode (edgesOfBits n (bits.map not)))))
    (hk : k ≤ n) :
    Fits (layout x) ↔ ∃ S, (toGraph n bits).IsNClique k S := by
  let a := layout x
  let es := edgesOfBits n (bits.map not)
  have hn : a.n = n := by simp [a, layout, vertexCount, hx]
  have ht : a.k = k := by simp [a, layout, targetSize, hx]
  have hs : a.spare = n - k := by simp [a, layout, spareCount, hx]
  have he : edges x = bitEncode es := by simp [edges, hx, es]
  have hm : es.length < a.m := by
    have hle := decoded_list_length_le (bitDecode_bitEncode es)
    simp only [a, layout, he]
    omega
  have hsum : a.k + a.spare = a.n := by omega
  let I := finCongr hn
  have hv (v : Fin a.n) : (I v).val = v.val := rfl
  have hm' (v : Fin a.n) (s : Fin a.m) :
      a.mark v s = true ↔ ∃ hi : s.val < es.length, v.val = es[s.val].1 ∨ v.val = es[s.val].2 :=
    mark_iff he _ _
  constructor
  · intro h
    obtain ⟨S, hcard, hmark⟩ := fits_clique hsum (by omega) h
    refine ⟨S.map I.toEmbedding, ?_, by simp [hcard, ht]⟩
    intro u hu v hv' hne
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hv'
    change I i ≠ I j ∧ adjBits n bits (I i).val (I j).val = true
    refine ⟨hne, ?_⟩
    have avoids (r t : Fin a.n) (hr : r ∈ S) (ht' : t ∈ S) (hlt : r.val < t.val) :
        adjBits n bits r.val t.val = true := by
      by_contra hfalse
      have hbad := nonedge_in hb hlt (I t).isLt (Bool.eq_false_of_not_eq_true hfalse)
      obtain ⟨u, hu, hentry⟩ := List.mem_iff_getElem.mp hbad
      let stage : Fin a.m := ⟨u, hu.trans hm⟩
      have h₁ : r ∈ S.filter (fun v => a.mark v stage = true) :=
        mem_filter.mpr ⟨hr, (hm' r stage).mpr ⟨hu, Or.inl (congrArg Prod.fst hentry).symm⟩⟩
      have h₂ : t ∈ S.filter (fun v => a.mark v stage = true) :=
        mem_filter.mpr ⟨ht', (hm' t stage).mpr ⟨hu, Or.inr (congrArg Prod.snd hentry).symm⟩⟩
      exact hlt.ne (congrArg Fin.val (card_le_one.mp (hmark stage) _ h₁ _ h₂))
    rw [hv, hv]
    have hnij : i.val ≠ j.val := fun h => hne (congrArg I (Fin.ext h))
    rcases Nat.lt_or_gt_of_ne hnij with hlt | hgt
    · exact avoids i j hi hj hlt
    · rw [adjBits_comm]
      exact avoids j i hj hi hgt
  · rintro ⟨U, hU⟩
    let S := U.map I.symm.toEmbedding
    apply clique_fits hsum S (by simp [S, hU.card_eq, ht])
    intro s
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hne
    obtain ⟨hi, hmi⟩ := mem_filter.mp hi
    obtain ⟨hj, hmj⟩ := mem_filter.mp hj
    have hiU : I i ∈ U := by
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hi
      simpa using hu
    have hjU : I j ∈ U := by
      obtain ⟨v, hv', rfl⟩ := mem_map.mp hj
      simpa using hv'
    have hcl := (hU.isClique hiU hjU (fun h => hne (I.injective h))).2
    obtain ⟨hbnd, hiEnd⟩ := (hm' i s).mp hmi
    obtain ⟨_, hjEnd⟩ := (hm' j s).mp hmj
    have hneg := (edgeEntry hb (List.getElem_mem (l := es) hbnd)).2.2
    rw [hv, hv] at hcl
    rcases hiEnd with h | h <;> rcases hjEnd with h' | h'
    · exact hne (Fin.ext (h.trans h'.symm))
    · rw [h, h', hneg] at hcl
      cases hcl
    · rw [h, h', adjBits_comm, hneg] at hcl
      cases hcl
    · exact hne (Fin.ext (h.trans h'.symm))

private theorem convert_correct (g : Bits → Bits)
    (hg : ∀ x, g x = bitEncode (instanceOf (layout x))) (x : Bits) :
    cliqueDec x = unitFlowShopChainsLateJobsDec
      (if goodInput x then g (context x) else []) := by
  cases hx : decodeKG x with
  | none =>
    simp only [good_reject hx, Bool.false_eq_true, ↓reduceIte, no_instance]
    exact kgDec_of_decodeKG_eq_none hx
  | some t =>
    obtain ⟨k, n, bits⟩ := t
    have he := decodeKG_eq_some_iff.mp hx
    subst x
    rw [Bool.eq_iff_iff]
    change kgDec _ _ = true ↔ _
    rw [kgDec_encodeKG_eq_true]
    by_cases h : goodInput (encodeKG k n bits) = true
    · obtain ⟨hb, hk⟩ := (good_encode k n bits).mp h
      simp only [h, ite_true, hg, unitFlowShopChainsLateJobsDec, bitDecode_bitEncode,
        decide_eq_true_eq, instance_formed, true_and, hb]
      rw [← fits_iff_feasible]
      exact (graph_fits hb (context_encode k n bits hk hb) hk).symm
    · rw [ite_eq_right h, no_instance]
      simp only [Bool.false_eq_true, iff_false]
      intro ⟨hb, S, hS⟩
      apply h
      apply (good_encode k n bits).mpr ⟨hb, ?_⟩
      rw [← hS.card_eq]
      simpa using (card_le_univ S)

/-- **SAT reduces to FLOW SHOP `F2|p_ij=1;chains|∑ U_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust (1999); Brucker and Knust, scheduling
classification, class `f_nop`. -/
public theorem satDec_polyManyOneRed_unitFlowShopChainsLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitFlowShopChainsLateJobsDec
    := by
  obtain ⟨g, hg, he⟩ := emitsInstance
  exact satDec_polyManyOneRed_cliqueDec.trans
    ⟨fun x => if goodInput x then g (context x) else [],
      polyIte polyGoodInput (polyContext.comp hg) (polyConst []), convert_correct g he⟩

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsLateJobs
