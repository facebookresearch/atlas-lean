/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletionDefs
import CSLibExt.Complexity.NPComplete.ThreePartitionHardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-machine multiprocessor flow shops with chains and weighted completion times

SAT reduces in polynomial time to the two-machine MPT flow shop with unit operations, chain
precedences and a bound on the weighted sum of completion times. The encoding and scheduling
conventions are those of `MPTFlowShopTwoMachinesUnitChainsWeightedCompletionDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion

open Finset MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open ThreePartition (ThreePartitionInstance ThreePartitionFeasible threePartitionDec)
open MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
  (MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance)
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule)
open MPTFlowShopTwoMachinesUnitChainsLateJobs (WellFormed)

private abbrev Inst := MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance
private abbrev stages : List (List ℕ) := [[0], [], [1]]
private def stride (b : ℕ) := 3 * b + 1
private def bonus (q : ℕ) := 4 * q + 3
private def goalCost (p b : ℕ) :=
  ∑ q ∈ range p, bonus q * (2 * (q * stride b) + 9)

-- A block is a consecutive part of a chain. Relative to the constant weight A, transfer
-- A from the first to the last job, then add the bonus c to the first job.
private def block (A c l : ℕ) : List ℕ :=
  (List.range l).map fun j => (if j = 0 then c else A) + if j + 1 = l then A else 0

private def weights (p b : ℕ) (a : List ℕ) (A : ℕ) : List ℕ :=
  let sk := (List.range p).flatMap fun q => block A (bonus q) b
  sk ++ sk ++ a.flatMap (block A 0)

private def offset (p b : ℕ) (a : List ℕ) (i : ℕ) := 2 * (p * b) + (a.take i).sum

private def links (p b : ℕ) (a : List ℕ) : List (ℕ × ℕ) :=
  let arcs := fun (s l : ℕ) => (List.range (l - 1)).map fun j => s + j
  let src := arcs 0 (p * b) ++ arcs (p * b) (p * b) ++
    (List.range a.length).flatMap fun i => arcs (offset p b a i) (a.getD i 0)
  ((List.range (p * stride b)).filter fun i => src.contains i).map fun i => (i, i + 1)

private def bound (p b m : ℕ) :=
  let n := p * stride b
  let g := goalCost p b
  (g + 1) * (n * (n + 5) / 2 + 3 * (n - (2 * p + m))) + g

private def makeShop (p b : ℕ) (a : List ℕ) : Inst :=
  (stages, weights p b a (goalCost p b + 1), links p b a, bound p b a.length)

private def scale (p : ℕ) := 4 * p + 10
private def pad (p B : ℕ) := p * B + B + 1
private def Triples (p B : ℕ) (as : List ℕ) :=
  ∃ g : Fin as.length → Fin p, (∀ q, (univ.filter fun i => g i = q).card = 3) ∧
    ∀ q, (∑ i ∈ univ.filter (fun i => g i = q), as.get i) = B
private def capacity (p B : ℕ) := scale p * (3 * pad p B + B)
private def sizes (p B : ℕ) (as : List ℕ) := as.map fun a => scale p * (pad p B + a)
private def shop (p B : ℕ) (as : List ℕ) := makeShop p (capacity p B - 1) (sizes p B as)

private def Packed (p b : ℕ) (a : List ℕ) : Prop :=
  ∃ bin : Fin a.length → Fin p, ∀ q : Fin p,
    (∑ i ∈ univ.filter (fun i => bin i = q), a.get i) = b + 1

private def run (f : ℕ → ℤ) (l s : ℕ) : ℤ := ∑ k ∈ range l, f (s + 3 * k)

private def Window (p b q t : ℕ) : Prop := 3 * b * q ≤ t ∧ t ≤ 3 * b * q + p + 2

-- The two long chains each have p blocks of length b, while each item is a single block.
-- The identity for all test functions records exactly which slots these progressions fill.
private structure Layout (p b : ℕ) (a : List ℕ) where
  s : ℕ → ℕ
  t : ℕ → ℕ
  u : Fin a.length → ℕ
  bounds : ∀ q < p, Window p b q (s q) ∧ Window p b q (t q) ∧ s q ≠ t q
  full : ∀ f : ℕ → ℤ, (∑ q ∈ range p, (run f b (s q) + run f b (t q))) +
    (∑ i, run f (a.get i) (u i)) = ∑ j ∈ range (p * stride b), f j
  cost : (∑ q ∈ range p, bonus q * (s q + t q + 6)) ≤ goalCost p b

private theorem ideal (p b : ℕ) (f : ℕ → ℤ) :
    (∑ q ∈ range p, (run f b (q * stride b + 1) + run f b (q * stride b + 2))) +
      (∑ q ∈ range p, run f (b + 1) (q * stride b)) = ∑ j ∈ range (p * stride b), f j := by
  have step (t d : ℕ) : run f d (t + 1) + run f d (t + 2) + run f (d + 1) t =
      ∑ j ∈ range (3 * d + 1), f (t + j) := by
    induction d with
    | zero => simp [run]
    | succ d ih =>
      unfold run at *
      rw [sum_range_succ _ d, sum_range_succ _ d, sum_range_succ _ (d + 1),
        show 3 * (d + 1) + 1 = 3 * d + 1 + 1 + 1 + 1 by omega, sum_range_succ _ (3 * d + 1 + 1 + 1),
        sum_range_succ _ (3 * d + 1 + 1), sum_range_succ _ (3 * d + 1), ← ih]
      rw [show t+1+3*d = t+(3*d+1) by omega, show t+2+3*d = t+(3*d+1+1) by omega,
        show t + 3 * (d + 1) = t + (3 * d + 1 + 1 + 1) by omega]
      ring
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ, sum_range_succ, Nat.succ_mul, sum_range_add, ← ih,
      show (∑ j ∈ range (stride b), f (p * stride b + j)) = _ from (step (p * stride b) b).symm]
    ring

-- On the allowed start window, the phase agrees with rel. Each item contributes zero
-- to the telescoping sum, and a long-chain block contributes 18 times its squared phase.
private def cubic (x : ℤ) := 2 * x ^ 3 + 9 * x ^ 2 + 9 * x
private def phase (p t : ℕ) : ℤ := ((t + 6 * p + 6 : ℕ) : ℤ) % (3 * (scale p : ℤ)) - 6 * p - 9
private def test (p t : ℕ) := cubic (phase p t) - cubic (phase p (t + 3))
private def rel (b q t : ℕ) : ℤ := (t : ℤ) - 3 * ((b : ℤ) + 1) * q - 3

private theorem block_moment {p b : ℕ} (hb : scale p ∣ b + 1) :
    (∀ l t, scale p ∣ l → run (test p) l t = 0) ∧
    ∀ q < p, ∀ t, Window p b q t → run (test p) b t = 18 * (rel b q t) ^ 2 := by
  have diff (l t : ℕ) : run (test p) l t = cubic (phase p t) - cubic (phase p (t + 3 * l)) := by
    induction l with
    | zero => simp [run]
    | succ l ih =>
      unfold run at *
      rw [sum_range_succ, ih, show t + 3 * (l + 1) = t + 3 * l + 3 by omega, test]
      ring
  have period (l t : ℕ) (hl : scale p ∣ l) : phase p (t + 3 * l) = phase p t := by
    obtain ⟨k, rfl⟩ := hl
    unfold phase
    rw [show t + 3 * (scale p * k) + 6 * p + 6 = (t + 6 * p + 6) + k * (3 * scale p) by ring]
    push_cast
    rw [Int.add_mul_emod_self_right]
  refine ⟨fun l t hl => by rw [diff, period _ _ hl, sub_self], ?_⟩
  intro q hq t ht
  have hmod (k v r : ℕ) (h : v + 6 * p + 6 = r + 3 * ((b + 1) * k)) (hr : r < 3 * scale p) :
      phase p v = (r : ℤ) - 6 * p - 9 := by
    have : scale p ∣ (b + 1) * k := dvd_mul_of_dvd_left hb k
    unfold phase
    rw [h]
    obtain ⟨k, hk⟩ := this
    rw [hk, show r + 3 * (scale p * k) = r + k * (3 * scale p) by ring]
    push_cast
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hr)]
  obtain ⟨lo, hi⟩ := ht
  let r := t + 6 * p + 6 - 3 * ((b + 1) * q)
  have hmul : 3 * ((b + 1) * q) = 3 * b * q + 3 * q := by ring
  have hr : t + 6 * p + 6 = r + 3 * ((b + 1) * q) := by unfold r; omega
  have hlow : 3 ≤ r := by omega
  have hhigh : r < 3 * scale p := by unfold scale; omega
  have e : (r : ℤ) - 6 * p - 9 = rel b q t := by
    unfold rel
    have he := congrArg Nat.cast (α := ℕ) (β := ℤ) hr
    push_cast at he
    linarith
  have e' : phase p (t + 3 * b) = rel b q t - 3 := by
    rw [hmod (q + 1) _ (r - 3) (by rw [Nat.mul_succ]; omega) (by omega)]
    omega
  rw [diff, hmod q t r hr hhigh, e, e']
  unfold cubic
  ring

private theorem pin {p b : ℕ} {a : List ℕ} (L : Layout p b a)
    (hb : scale p ∣ b + 1) (ha : ∀ i, scale p ∣ a.get i) :
    ∀ q < p, (L.s q = q * stride b + 1 ∧ L.t q = q * stride b + 2) ∨
      (L.t q = q * stride b + 1 ∧ L.s q = q * stride b + 2) := by
  obtain ⟨cancel, eval⟩ := block_moment hb
  have cover := (L.full (test p)).trans (ideal p b (test p)).symm
  rw [sum_eq_zero (s := (univ : Finset (Fin a.length))) (fun i _ => cancel _ _ (ha i)),
    sum_eq_zero (s := range p) (f := fun q => run (test p) (b + 1) (q * stride b))
      (fun _ _ => cancel _ _ hb), add_zero, add_zero] at cover
  let D (q t : ℕ) : ℤ := (t : ℤ) - ↑(q * stride b)
  -- The quadratic term is fixed by the moment identity. The linear term is the bonus
  -- cost. Their sum differs by a constant from this nonnegative integer penalty.
  let err (q t : ℕ) : ℤ := (D q t - 1) * (D q t - 2)
  have nonneg (q t : ℕ) : 0 ≤ err q t := by
    unfold err
    by_cases h : D q t ≤ 1
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have iden (q : ℕ) (hq : q ∈ range p) :
      18 * (err q (L.s q) + err q (L.t q)) =
      (run (test p) b (L.s q) + run (test p) b (L.t q)) -
      (run (test p) b (q * stride b + 1) + run (test p) b (q * stride b + 2)) +
      18 * ((↑(bonus q * (L.s q + L.t q + 6)) : ℤ) - ↑(bonus q * (2 * (q * stride b) + 9))) := by
    have h := mem_range.mp hq
    have eq : q * stride b = 3 * b * q + q := by unfold stride; ring
    obtain ⟨hs, ht, _⟩ := L.bounds q h
    rw [eval q h _ hs, eval q h _ ht, eval q h _ (show Window p b q (q * stride b + 1) by
      unfold Window; omega), eval q h _ (show Window p b q (q*stride b+2) by unfold Window; omega)]
    unfold err D rel bonus stride
    push_cast
    ring
  have hc := Int.ofNat_le.mpr L.cost
  unfold goalCost at hc
  rw [Nat.cast_sum, Nat.cast_sum] at hc
  have total : (∑ q ∈ range p, (err q (L.s q) + err q (L.t q))) = 0 := by
    have he := sum_congr rfl iden
    conv_rhs at he => rw [sum_add_distrib, sum_sub_distrib, cover, sub_self, zero_add,
      ← mul_sum, sum_sub_distrib]
    rw [← mul_sum] at he
    have low : 0 ≤ ∑ q ∈ range p, (err q (L.s q) + err q (L.t q)) :=
      sum_nonneg fun _ _ => add_nonneg (nonneg _ _) (nonneg _ _)
    omega
  intro q hq
  have he := (sum_eq_zero_iff_of_nonneg fun i _ => add_nonneg (nonneg i (L.s i))
    (nonneg i (L.t i))).mp total q (mem_range.mpr hq)
  have hs : err q (L.s q) = 0 := by have := nonneg q (L.s q); have := nonneg q (L.t q); omega
  have ht : err q (L.t q) = 0 := by omega
  simp only [err, D, mul_eq_zero] at hs ht
  have := (L.bounds q hq).2.2
  omega

private theorem decode_layout {p b : ℕ} {a : List ℕ} (L : Layout p b a)
    (hb : 0 < b) (ha : ∀ i, 0 < a.get i)
    (h : ∀ q < p, (L.s q = q * stride b + 1 ∧ L.t q = q * stride b + 2) ∨
      (L.t q = q * stride b + 1 ∧ L.s q = q * stride b + 2)) : Packed p b a := by
  classical
  have holes (f : ℕ → ℤ) : (∑ i, run f (a.get i) (L.u i)) =
      ∑ q ∈ range p, run f (b + 1) (q * stride b) := by
    have E := (L.full f).trans (ideal p b f).symm
    have eq : (∑ q ∈ range p, (run f b (L.s q) + run f b (L.t q))) =
        ∑ q ∈ range p, (run f b (q * stride b + 1) + run f b (q * stride b + 2)) := by
      refine sum_congr rfl fun q hq => ?_
      rcases h q (mem_range.mp hq) with ⟨hs, ht⟩|⟨ht, hs⟩ <;> rw [hs, ht]; ring
    rw [eq] at E
    exact add_left_cancel E
  have hpos : 0 < stride b := by unfold stride; omega
  have coord (q k : ℕ) (hk : k < b + 1) :
      (q * stride b + 3 * k) / stride b = q ∧ (q * stride b + 3 * k) % stride b = 3 * k := by
    have lt : 3 * k < stride b := by unfold stride; omega
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt lt,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt, zero_add]
    exact ⟨rfl, rfl⟩
  let bad (t : ℕ) : ℤ := if t / stride b < p ∧ t % stride b % 3 = 0 then 0 else 1
  have hbad (t : ℕ) : 0 ≤ bad t := by unfold bad; split <;> omega
  have H := holes bad
  rw [sum_eq_zero (s := range p) (f := fun q => run bad (b + 1) (q * stride b)) (by
    intro q hq
    refine sum_eq_zero fun k hk => ?_
    obtain ⟨h1, h2⟩ := coord q k (mem_range.mp hk)
    simp [bad, h1, h2, mem_range.mp hq])] at H
  have good (i : Fin a.length) (k : ℕ) (hk : k < a.get i) :
      (L.u i + 3 * k) / stride b < p ∧ (L.u i + 3 * k) % stride b % 3 = 0 := by
    unfold run at H
    have hi := (sum_eq_zero_iff_of_nonneg fun i _ =>
      sum_nonneg fun j _ => hbad (L.u i + 3 * j)).mp H i (mem_univ i)
    have ij := (sum_eq_zero_iff_of_nonneg fun j _ => hbad (L.u i+3*j)).mp hi k (mem_range.mpr hk)
    simpa [bad] using ij
  let bin (i : Fin a.length) : Fin p := ⟨L.u i / stride b, by simpa using (good i 0 (ha i)).1⟩
  have same (i : Fin a.length) (k : ℕ) (hk : k < a.get i) :
      (L.u i + 3 * k) / stride b = (bin i).val := by
    induction k with
    | zero => simp [bin]
    | succ k ih =>
      rw [← ih (by omega)]
      let t := L.u i + 3 * k
      have he : L.u i + 3 * (k + 1) = t + 3 := by unfold t; omega
      have hx := (good i (k + 1) hk).2
      rw [he] at hx ⊢
      have hm := Nat.mod_lt t hpos
      have eq := Nat.mod_add_div t (stride b)
      have mod3 : t % stride b % 3 = 0 := (good i k (by omega)).2
      have lim : t % stride b + 3 < stride b := by
        by_contra hn
        have hlast : t % stride b = 3 * b := by unfold stride at *; omega
        have Ht : t + 3 = 2 + (t / stride b + 1) * stride b := by
          rw [Nat.succ_mul, Nat.mul_comm (t / stride b)]
          unfold stride at *; omega
        rw [Ht, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (show 2 < stride b by unfold stride; omega)] at hx
        norm_num at hx
      have Ht : t + 3 = (t % stride b + 3) + (t / stride b) * stride b := by
        rw [Nat.mul_comm (t / stride b)]; omega
      rw [Ht, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt lim, zero_add]
  refine ⟨bin, fun q => ?_⟩
  let f : ℕ → ℤ := fun t => if t / stride b = q.val then 1 else 0
  have he := holes f
  have left (i : Fin a.length) : run f (a.get i) (L.u i) =
      if bin i = q then (a.get i : ℤ) else 0 := by
    unfold run
    rw [sum_congr rfl (g := fun _ => if bin i = q then (1 : ℤ) else 0) (by
      intro k hk; simp [f, same i k (mem_range.mp hk), Fin.val_inj])]
    by_cases hi : bin i = q <;> simp [hi]
  have right (j : ℕ) : run f (b + 1) (j * stride b) =
      if j = q.val then ((b + 1 : ℕ) : ℤ) else 0 := by
    unfold run
    rw [sum_congr rfl (g := fun _ => if j = q.val then (1 : ℤ) else 0) (by
      intro k hk; simp [f, (coord j k (mem_range.mp hk)).1])]
    by_cases hj : j = q.val <;> simp [hj]
  simp only [left, right, ← sum_filter] at he
  rw [show (range p).filter (fun j => j = q.val) = {q.val} by
    ext j; simp, sum_singleton] at he
  exact_mod_cast he

-- For the chosen stages only the first and last operations occupy machines. The earliest
-- possible completion at a given first slot can be attained simultaneously for all jobs.
private def Times (w : List ℕ) (r : List (ℕ × ℕ)) (K : ℕ) : Prop :=
  ∃ T : ℕ → ℕ,
    (∀ i < w.length, ∀ j < w.length, T i = T j → i = j) ∧
    (∀ e ∈ r, T e.1 + 3 ≤ T e.2) ∧
    (∑ j ∈ range w.length, w.getD j 0 * (T j + 3)) ≤ K

private theorem times_iff (w : List ℕ) (r : List (ℕ × ℕ)) (K : ℕ)
    (hr : ∀ e ∈ r, e.1 < w.length ∧ e.2 < w.length) :
    MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible (stages, w, r, K) ↔ Times w r K := by
  have comp (σ : Fin w.length → Fin 3 → ℕ) (j : Fin w.length)
      (h : σ j 0 + 1 ≤ σ j 1) (k : σ j 1 + 1 ≤ σ j 2) :
      completionTime (fun _ _ => 1) σ j = σ j 2 + 1 := by
    apply le_antisymm
    · refine Finset.sup_le fun s _ => ?_
      fin_cases s <;> simp <;> omega
    · exact le_sup (f := fun s => σ j s + 1) (mem_univ 2)
  have sumT (T : ℕ → ℕ) : (∑ j ∈ range w.length, w.getD j 0 * (T j + 3)) =
      ∑ j : Fin w.length, w.get j * (T j.val + 3) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => by simp [List.getD, j.isLt]
  change (∃ σ : Fin w.length → Fin 3 → ℕ, IsMPTPrecedenceSchedule stages r σ ∧
    ∑ j, w.get j * completionTime (fun _ _ => 1) σ j ≤ K) ↔ _
  constructor
  · rintro ⟨σ, ⟨⟨flow, cap⟩, prec⟩, cost⟩
    let T (j : ℕ) := if hj : j < w.length then σ ⟨j, hj⟩ 0 else 0
    have et (j : Fin w.length) : T j.val = σ j 0 := by simp [T]
    have ec (j : Fin w.length) : T j.val + 3 ≤ completionTime (fun _ _ => 1) σ j := by
      have h : σ j 0 + 1 ≤ σ j 1 := flow j 0 (by decide)
      have k : σ j 1 + 1 ≤ σ j 2 := flow j 1 (by decide)
      rw [et, comp σ j h k]; omega
    refine ⟨T, ?_, ?_, ?_⟩
    · intro i hi j hj he
      by_contra hne
      have h := cap ⟨i, hi⟩ 0 ⟨j, hj⟩ 0 (by simp [hne]) ⟨0, by simp [stages], by simp [stages]⟩
      simp only [T, dite_eq_left hi, dite_eq_left hj] at he
      simp [he] at h
    · intro e he
      obtain ⟨hi, hj⟩ := hr e he
      have hp := prec ⟨e.1, hi⟩ ⟨e.2, hj⟩ he 0
      exact (ec ⟨e.1, hi⟩).trans (hp.trans_eq (et ⟨e.2, hj⟩).symm)
    · rw [sumT]
      exact (sum_le_sum fun j _ => Nat.mul_le_mul_left _ (ec j)).trans cost
  · rintro ⟨T, inj, prec, cost⟩
    let σ (j : Fin w.length) (s : Fin 3) := T j + s.val
    have ec (j : Fin w.length) : completionTime (fun _ _ => 1) σ j = T j + 3 := by
      rw [comp σ j (by simp [σ]) (by simp [σ])]; simp [σ]
    refine ⟨σ, ⟨⟨fun j s hs => by simp [σ, Nat.add_assoc], ?_⟩, ?_⟩, ?_⟩
    · rintro i s j t hne ⟨k, hk, hl⟩
      have he : s = t := by
        fin_cases s <;> fin_cases t <;> simp [stages] at hk hl ⊢ <;> omega
      subst t
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [mem_Ico, σ] at hx hy
      have e := inj i i.isLt j j.isLt (by omega)
      exact hne (by rw [Fin.ext e])
    · intro i j he s
      have hp : T i + 3 ≤ T j := prec (i.val, j.val) he
      exact (ec i).trans_le (by unfold σ; omega)
    · rw [sumT] at cost
      simpa only [ec] using cost

private def cuts {M : Type} [AddCommMonoid M] (p b : ℕ) (a : List ℕ)
    (f : ℕ → ℕ → ℕ → M) : M :=
  (∑ q ∈ range p, (f (q * b) b (bonus q) + f (p * b + q * b) b (bonus q))) +
    ∑ i : Fin a.length, f (offset p b a i) (a.get i) 0

private def Each (p b : ℕ) (a : List ℕ) (P : ℕ → ℕ → Prop) :=
  (∀ q < p, P (q * b) b ∧ P (p * b + q * b) b) ∧ ∀ i : Fin a.length, P (offset p b a i) (a.get i)

private def applyList {M : Type} [AddCommMonoid M] (f : ℕ → ℕ → M) (x : ℕ)
    (w : List ℕ) := ∑ j ∈ range w.length, f (x + j) (w.getD j 0)

private theorem slice {M : Type} [AddCommMonoid M] (p b : ℕ) (a : List ℕ) (A : ℕ)
    (f : ℕ → ℕ → M) :
    (weights p b a A).length = 2 * (p * b) + a.sum ∧
    applyList f 0 (weights p b a A) = cuts p b a fun x l c => applyList f x (block A c l) := by
  have app (x : ℕ) (u v : List ℕ) : applyList f x (u ++ v) =
      applyList f x u + applyList f (x + u.length) v := by
    unfold applyList
    rw [List.length_append, sum_range_add]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have h := mem_range.mp hj
      simp [List.getD, List.getElem?_append_left h]
    · refine sum_congr rfl fun j hj => ?_
      simp [List.getD, List.getElem?_append_right (show u.length ≤ u.length + j by omega),
        Nat.add_assoc]
  let sk (n : ℕ) := (List.range n).flatMap fun q => block A (bonus q) b
  have sl (n : ℕ) : (sk n).length = n * b := by
    induction n with
    | zero => simp [sk]
    | succ n ih =>
      unfold sk at *
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [block, Nat.succ_mul]
  have st (x n : ℕ) : applyList f x (sk n) =
      ∑ q ∈ range n, applyList f (x + q * b) (block A (bonus q) b) := by
    induction n with
    | zero => simp [sk, applyList]
    | succ n ih =>
      rw [show sk (n + 1) = sk n ++ block A (bonus n) b by simp [sk, List.range_succ],
        app, sl, ih, sum_range_succ]
  have al (w : List ℕ) : (w.flatMap (block A 0)).length = w.sum := by
    induction w with
    | nil => rfl
    | cons l w ih => rw [List.flatMap_cons, List.length_append, ih]; simp [block]
  have atake (k : ℕ) (hk : k ≤ a.length) :
      applyList f (2 * (p * b)) ((a.take k).flatMap (block A 0)) =
      ∑ i ∈ range k, applyList f (offset p b a i) (block A 0 (a.getD i 0)) := by
    induction k with
    | zero => simp [applyList]
    | succ k ih =>
      have h : k < a.length := hk
      rw [List.take_succ_eq_append_getElem h, List.flatMap_append, app, al, ih (by omega),
        sum_range_succ]
      simp [List.getD, h, offset]
  have it := atake a.length le_rfl
  rw [List.take_length, ← Fin.sum_univ_eq_sum_range] at it
  change (sk p ++ sk p ++ a.flatMap (block A 0)).length = _ ∧
    applyList f 0 (sk p ++ sk p ++ a.flatMap (block A 0)) = _
  constructor
  · simp [sl, al, two_mul, add_assoc]
  · rw [app, app, List.length_append, sl, zero_add, ← two_mul, zero_add, it, st, st]
    unfold cuts
    rw [sum_add_distrib]
    simp [List.getD]

private def Span (T : ℕ → ℕ) (x l : ℕ) :=
  ∀ j, j + 1 < l → T (x + j) + 3 ≤ T (x + j + 1)

private def chains (p b : ℕ) (a : List ℕ) (T : ℕ → ℕ) :=
  Span T 0 (p * b) ∧ Span T (p * b) (p * b) ∧
    ∀ i : Fin a.length, Span T (offset p b a i) (a.get i)

private theorem data_spec {p b : ℕ} {a : List ℕ} (hs : a.sum = p * (b + 1)) (A : ℕ) :
    (weights p b a A).length = p * stride b ∧
    F3UnitChainsLateJobs.ChainsWellFormed (p * stride b) (links p b a) ∧
    ∀ T, (∀ e ∈ links p b a, T e.1 + 3 ≤ T e.2) ↔ chains p b a T := by
  have hn : p * stride b = 2 * (p * b) + a.sum := by rw [hs]; unfold stride; ring
  have hitem (i : Fin a.length) : offset p b a i + a.get i ≤ p * stride b := by
    rw [hn, offset, add_assoc]
    apply Nat.add_le_add_left
    have E : (a.take (i.val + 1)).sum + (a.drop (i.val + 1)).sum = a.sum := by
      rw [← List.sum_append, List.take_append_drop]
    rw [List.take_succ_eq_append_getElem i.isLt, List.sum_append, List.sum_singleton] at E
    simp only [List.get_eq_getElem]; omega
  have mem (e : ℕ × ℕ) : e ∈ links p b a ↔
      (∃ j, j + 1 < p * b ∧ (0 + j, 0 + j + 1) = e) ∨
      (∃ j, j + 1 < p * b ∧ (p * b + j, p * b + j + 1) = e) ∨
      (∃ i : Fin a.length, ∃ j, j+1 < a.get i ∧ (offset p b a i+j,offset p b a i+j+1) = e) := by
    simp only [links, List.mem_map, List.mem_filter, List.mem_range, List.contains_iff_mem,
      List.mem_append, List.mem_flatMap, or_assoc]
    constructor
    · rintro ⟨k, ⟨_, (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)⟩, rfl⟩
      · exact .inl ⟨j, by omega, rfl⟩
      · exact .inr (.inl ⟨j, by omega, rfl⟩)
      · simp [List.getD, hi] at hj
        exact .inr (.inr ⟨⟨i, hi⟩, j, by simpa using show j + 1 < a[i] by omega, rfl⟩)
    · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, j, hj, rfl⟩)
      · exact ⟨_, ⟨by omega, .inl ⟨j, by omega, rfl⟩⟩, rfl⟩
      · exact ⟨_, ⟨by omega, .inr (.inl ⟨j, by omega, rfl⟩)⟩, rfl⟩
      · have := hitem i
        exact ⟨_, ⟨by omega, .inr (.inr ⟨i.val, i.isLt, j, by
          simpa [List.getD] using show j < a.get i - 1 by omega, rfl⟩)⟩, rfl⟩
  have valid (e : ℕ × ℕ) (he : e ∈ links p b a) : e.2 = e.1 + 1 ∧ e.2 < p * stride b := by
    rcases (mem e).mp he with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨i, j, hj, rfl⟩
    · exact ⟨rfl, by dsimp; omega⟩
    · exact ⟨rfl, by dsimp; omega⟩
    · have := hitem i; exact ⟨rfl, by dsimp; omega⟩
  refine ⟨(slice p b a A (fun _ _ => (0 : ℕ))).1.trans hn.symm, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply List.Nodup.map (f := fun i : ℕ => (i, i + 1)) (fun _ _ h => congrArg Prod.fst h)
    exact List.Nodup.filter _ List.nodup_range
  · intro e he; have := valid e he; omega
  · intro e he d hd h; exact Prod.ext h (by have := valid e he; have := valid d hd; omega)
  · intro e he d hd h; exact Prod.ext (by have := valid e he; have := valid d hd; omega) h
  · intro i h
    have lt : ∀ u v, Relation.TransGen (fun x y => (x, y) ∈ links p b a) u v → u < v := by
      intro u v hv
      induction hv with
      | single h => have e := (valid _ h).1; dsimp at e; omega
      | tail _ h ih => have e := (valid _ h).1; dsimp at e; omega
    exact lt_irrefl _ (lt i i h)
  · intro T
    simp only [mem, or_imp, forall_exists_index, and_imp, forall_and, chains, Span]
    constructor
    · rintro ⟨s, t, u⟩
      exact ⟨fun j hj => s _ j hj rfl, fun j hj => t _ j hj rfl, fun i j hj => u _ i j hj rfl⟩
    · rintro ⟨s, t, u⟩
      exact ⟨fun _ j hj he => he ▸ s j hj, fun _ j hj he => he ▸ t j hj,
        fun _ i j hj he => he ▸ u i j hj⟩

private def slack (T : ℕ → ℕ) (x l : ℕ) := T (x + (l - 1)) - (T x + 3 * (l - 1))
private def Tight (T : ℕ → ℕ) (x l : ℕ) := ∀ k < l, T (x + k) = T x + 3 * k

private theorem span_facts {T : ℕ → ℕ} {x l : ℕ} (h : Span T x l) :
    (∀ i j, i ≤ j → j < l → T (x + i) + 3 * (j - i) ≤ T (x + j)) ∧
    (slack T x l = 0 ↔ Tight T x l) ∧
    ∀ A c, applyList (fun j w => w * (T j + 3)) x (block A c l) =
      A * ((∑ k ∈ range l, (T (x + k) + 3)) + 3 * (l - 1) + slack T x l) +
        (if l = 0 then 0 else c * (T x + 3)) := by
  have dist (i j : ℕ) (hij : i ≤ j) (hj : j < l) : T (x + i) + 3 * (j - i) ≤ T (x + j) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have he := h j hj
      have := ih (by omega)
      rw [add_assoc] at he; omega
  refine ⟨dist, ?_, ?_⟩
  · unfold slack Tight
    constructor
    · intro he k hk
      have h1 := dist 0 k (by omega) hk
      have h2 := dist k (l - 1) (by omega) (by omega)
      simp at h1; omega
    · intro he
      by_cases hl : l = 0
      · simp [hl]
      · rw [he _ (by omega), Nat.sub_self]
  intro A c
  by_cases hl : l = 0
  · simp [hl, block, applyList, slack]
  have d := dist 0 (l - 1) (by omega) (by omega)
  simp only [add_zero, Nat.sub_zero] at d
  let C (k : ℕ) := T (x + k) + 3
  have he : applyList (fun j w => w * (T j + 3)) x (block A c l) + A * C 0 =
      A * (∑ k ∈ range l, C k) + c * C 0 + A * C (l - 1) := by
    have aux (k : ℕ) (hk : k ∈ range l) :
        (block A c l).getD k 0 * C k + (if k = 0 then A * C 0 else 0) =
          A * C k + (if k = 0 then c * C 0 else 0) + (if k = l - 1 then A * C (l - 1) else 0) := by
      have hkl := mem_range.mp hk
      have hw : (block A c l).getD k 0 =
          (if k = 0 then c else A) + if k + 1 = l then A else 0 := by
        simp [block, List.getD, hkl]
      simp only [hw, show k + 1 = l ↔ k = l - 1 by omega]
      split_ifs with hz ht ht
      · rw [← ht, hz]; ring
      · rw [hz]; ring
      · rw [ht]; ring
      · ring
    have E := sum_congr rfl aux
    simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', mem_range,
      show 0 < l by omega, show l - 1 < l by omega, ↓reduceIte] at E
    unfold applyList
    rw [show (block A c l).length = l by simp [block]]
    exact E
  have ht : C (l - 1) = C 0 + 3 * (l - 1) + slack T x l := by unfold C slack; simp; omega
  rw [ht] at he
  rw [ite_eq_right hl]
  change _ = A * ((∑ k ∈ range l, C k) + 3 * (l - 1) + slack T x l) + c * (T x + 3)
  have h0 : C 0 = T x + 3 := by simp [C]
  rw [h0] at he
  nlinarith only [he]

private def mass (p b : ℕ) (a : List ℕ) (T : ℕ → ℕ) :=
  cuts p b a fun x l _ => slack T x l
private def score (p b : ℕ) (T : ℕ → ℕ) :=
  ∑ q ∈ range p, bonus q * (T (q * b) + T (p * b + q * b) + 6)

private theorem accounting {p b : ℕ} {a : List ℕ} (hb : 0 < b) (ha : ∀ i, 0 < a.get i)
    (hs : a.sum = p * (b + 1)) {T : ℕ → ℕ} (ch : chains p b a T) :
    (mass p b a T = 0 ↔ Each p b a (Tight T)) ∧
    ∀ A, applyList (fun j w => w * (T j + 3)) 0 (weights p b a A) =
      A * ((∑ j ∈ range (p * stride b), (T j + 3)) + 3 * (p * stride b - (2 * p + a.length)) +
        mass p b a T) + score p b T := by
  have subspan (q : ℕ) (hq : q < p) : Span T (q * b) b ∧ Span T (p * b + q * b) b := by
    have hl := Nat.mul_le_mul_right b (show q + 1 ≤ p by omega)
    rw [Nat.succ_mul] at hl
    constructor
    · intro j hj
      simpa using ch.1 (q * b + j) (by omega)
    · intro j hj
      simpa only [add_assoc] using ch.2.1 (q * b + j) (by omega)
  constructor
  · unfold mass cuts Each
    rw [Nat.add_eq_zero_iff, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),
      sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp only [mem_range, mem_univ, forall_const, Nat.add_eq_zero_iff]
    exact and_congr (forall_congr' fun q => forall_congr' fun hq => and_congr
      (span_facts (subspan q hq).1).2.1 (span_facts (subspan q hq).2).2.1)
      (forall_congr' fun i => (span_facts (ch.2.2 i)).2.1)
  intro A
  let C (x l : ℕ) := ∑ j ∈ range l, (T (x + j) + 3)
  let cost (x l c : ℕ) := applyList (fun j w => w * (T j + 3)) x (block A c l)
  have local_cost (x l c : ℕ) (hl : 0 < l) (h : Span T x l) :
      cost x l c = A * (C x l + 3 * (l - 1) + slack T x l) + c * (T x + 3) := by
    unfold cost; rw [(span_facts h).2.2, ite_eq_right hl.ne']
  have all_cost : cuts p b a cost = A * (cuts p b a (fun x l _ => C x l) +
      3 * cuts p b a (fun _ l _ => l - 1) + mass p b a T) + score p b T := by
    have key : cuts p b a cost = cuts p b a (fun x l c =>
        A * (C x l + 3 * (l - 1) + slack T x l) + c * (T x + 3)) := by
      unfold cuts
      refine congrArg₂ (· + ·) (sum_congr rfl fun q hq => ?_) (sum_congr rfl fun i _ => ?_)
      · obtain ⟨h, k⟩ := subspan q (mem_range.mp hq)
        rw [local_cost _ _ _ hb h, local_cost _ _ _ hb k]
      · exact local_cost _ _ _ (ha i) (ch.2.2 i)
    rw [key]
    unfold mass score cuts
    have sc : (∑ q ∈ range p, bonus q * (T (q * b) + T (p * b + q * b) + 6)) =
        ∑ q ∈ range p, (bonus q * (T (q * b) + 3) + bonus q * (T (p * b + q * b) + 3)) := by
      exact sum_congr rfl fun _ _ => by ring
    rw [sc]
    simp only [zero_mul, add_zero, mul_add, sum_add_distrib, ← mul_sum]
    ring
  have total : cuts p b a (fun x l _ => C x l) = ∑ j ∈ range (p * stride b), (T j + 3) := by
    have he := (slice p b a A (fun j _ => T j + 3)).2
    simp only [applyList, (data_spec hs A).1, zero_add, show ∀ l c, (block A c l).length = l by
      intros; simp [block]] at he
    exact he.symm
  have gaps : cuts p b a (fun _ l _ => l - 1) = p * stride b - (2 * p + a.length) := by
    have h : (∑ i, (a.get i - 1)) + a.length = a.sum := by
      have he : (∑ i : Fin a.length, (a.get i - 1 + 1)) = ∑ i, a.get i :=
        sum_congr rfl fun i _ => Nat.sub_add_cancel (ha i)
      rw [sum_add_distrib, ← List.sum_ofFn (f := a.get), List.ofFn_get] at he
      simpa using he
    unfold cuts
    rw [sum_const, card_range, smul_eq_mul]
    have hh : p * (b - 1) + p = p * b := by rw [← Nat.mul_succ, show (b - 1).succ = b by omega]
    change p * ((b - 1) + (b - 1)) + (∑ i, (a.get i - 1)) = _
    rw [mul_add, show p * stride b = 2 * (p * b) + a.sum by rw [hs]; unfold stride; ring]
    omega
  rw [(slice p b a A _).2]
  change cuts p b a cost = _
  rw [all_cost, total, gaps]

private def Dense (n : ℕ) (T : ℕ → ℕ) :=
  ∀ f : ℕ → ℤ, ∑ j ∈ range n, f (T j) = ∑ j ∈ range n, f j

private theorem total_lower (n : ℕ) (T : ℕ → ℕ) :
    ((∑ j ∈ range n, (j + 3)) = n * (n + 5) / 2) ∧
    ((∀ i < n, ∀ j < n, T i = T j → i = j) →
      n * (n + 5) / 2 ≤ ∑ j ∈ range n, (T j + 3) ∧
      ((∑ j ∈ range n, (T j + 3)) ≤ n * (n + 5) / 2 →
        Dense n T ∧ ∀ i < n, T i < n)) := by
  have exact_sum : (∑ j ∈ range n, (j + 3)) = n * (n + 5) / 2 := by
    have e : (∑ j ∈ range n, (j + 3)) * 2 = n * (n + 5) := by
      rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, add_mul, sum_range_id_mul_two]
      cases n with
      | zero => rfl
      | succ n => rw [Nat.add_sub_cancel]; ring
    omega
  refine ⟨exact_sum, fun inj => ?_⟩
  let A := (range n).image T
  have hinj : Set.InjOn T (range n : Finset ℕ) :=
    fun i hi j hj he => inj i (mem_range.mp hi) j (mem_range.mp hj) he
  have hcard : A.card = (range n).card := card_image_of_injOn hinj
  let D := A \ range n
  let E := range n \ A
  have he : E.card = D.card := card_sdiff_comm hcard.symm
  have lt : (∑ j ∈ E, (j + 3)) ≤ E.card * (n + 2) := by
    simpa using sum_le_sum (s := E) (f := fun j => j + 3) (g := fun _ => n + 2)
      (fun j hj => by have := mem_range.mp (mem_sdiff.mp hj).1; omega)
  have gt : D.card * (n + 3) ≤ (∑ j ∈ D, (j + 3)) := by
    simpa using sum_le_sum (s := D) (f := fun _ => n + 3) (g := fun j => j + 3)
      (fun j hj => by have := (mem_sdiff.mp hj).2; simp at this; omega)
  rw [he] at lt
  rw [show n + 3 = (n + 2) + 1 by omega, Nat.mul_succ] at gt
  have e (S R : Finset ℕ) : (∑ j ∈ S \ R, (j + 3)) + ∑ j ∈ R, (j + 3) =
      ∑ j ∈ S ∪ R, (j + 3) := by rw [← sum_union sdiff_disjoint, sdiff_union_self_eq_union]
  have el := e (range n) A
  rw [union_comm] at el
  have er := e A (range n)
  have et : (∑ j ∈ A, (j + 3)) = ∑ j ∈ range n, (T j + 3) := sum_image hinj
  change (∑ j ∈ E, (j + 3)) + _ = _ at el
  change (∑ j ∈ D, (j + 3)) + _ = _ at er
  refine ⟨by omega, fun hc => ?_⟩
  have hD : D.card = 0 := by omega
  have eq : A = range n := eq_of_subset_of_card_le
    (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hD)) hcard.ge
  constructor
  · intro f
    have h : (∑ j ∈ A, f j) = ∑ j ∈ range n, f (T j) := sum_image hinj
    rw [eq] at h; exact h.symm
  · intro i hi
    have h : T i ∈ A := mem_image_of_mem _ (mem_range.mpr hi)
    rw [eq] at h; exact mem_range.mp h

private theorem complete_blocks {p b : ℕ} {a : List ℕ} (hs : a.sum = p * (b + 1))
    {T : ℕ → ℕ} (ht : Each p b a (Tight T)) :
    Dense (p * stride b) T ↔ ∀ f : ℕ → ℤ,
      (∑ q ∈ range p, (run f b (T (q * b)) + run f b (T (p * b + q * b)))) +
      (∑ i : Fin a.length, run f (a.get i) (T (offset p b a i))) =
      ∑ j ∈ range (p * stride b), f j := by
  refine forall_congr' fun f => ?_
  have he := (slice p b a 0 (fun j _ => f (T j))).2
  simp only [applyList, (data_spec hs 0).1, zero_add, show ∀ l c, (block 0 c l).length = l by
    intros; simp [block]] at he
  rw [he]
  have eq (x l : ℕ) (h : Tight T x l) :
      (∑ j ∈ range l, f (T (x + j))) = run f l (T x) :=
    sum_congr rfl fun j hj => congrArg f (h j (mem_range.mp hj))
  unfold cuts
  apply iff_of_eq
  apply congrArg (fun z : ℤ => z = ∑ j ∈ range (p * stride b), f j)
  refine congrArg₂ (· + ·) (sum_congr rfl fun q hq => ?_) (sum_congr rfl fun i _ => ?_)
  · obtain ⟨h, k⟩ := ht.1 q (mem_range.mp hq)
    exact congrArg₂ (· + ·) (eq _ _ h) (eq _ _ k)
  · exact eq _ _ (ht.2 i)

private theorem optimal {p b : ℕ} {a : List ℕ} (hb : 0 < b)
    (ha : ∀ i, 0 < a.get i) (hs : a.sum = p * (b + 1)) :
    MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible (makeShop p b a) ↔
    ∃ T : ℕ → ℕ, chains p b a T ∧ Dense (p * stride b) T ∧ Each p b a (Tight T) ∧
      score p b T ≤ goalCost p b ∧ (∀ i < p * stride b, T i < p * stride b) ∧
      (∀ i < p * stride b, ∀ j < p * stride b, T i = T j → i = j) := by
  let n := p * stride b
  let g := goalCost p b
  obtain ⟨hw, hr, hch⟩ := data_spec hs (g + 1)
  unfold makeShop
  rw [times_iff _ _ _ (by rw [hw]; exact hr.2.1)]
  unfold Times
  rw [hw]
  refine exists_congr fun T => ?_
  rw [hch]
  have cost (ch : chains p b a T) :
      (∑ j ∈ range n, (weights p b a (g + 1)).getD j 0 * (T j + 3)) =
        (g + 1) * ((∑ j ∈ range n, (T j + 3)) + 3 * (n - (2 * p + a.length)) + mass p b a T) +
          score p b T := by
    have E := (accounting hb ha hs ch).2 (g + 1)
    simp only [applyList, hw, zero_add] at E
    exact E
  constructor
  · rintro ⟨inj, ch, hc⟩
    have hu := (total_lower n T).2 inj
    change (∑ j ∈ range n, (weights p b a (g + 1)).getD j 0 * (T j + 3)) ≤
      (g + 1) * (n * (n + 5) / 2 + 3 * (n - (2 * p + a.length))) + g at hc
    rw [cost ch] at hc
    have hl := hu.1
    have he : (∑ j ∈ range n, (T j + 3)) + mass p b a T ≤ n * (n + 5) / 2 := by
      by_contra! h
      have hx := Nat.mul_le_mul_left (g+1) (show n*(n+5)/2+3*(n-(2*p+a.length))+1 ≤
        (∑ j ∈ range n, (T j + 3)) + 3 * (n - (2 * p + a.length)) + mass p b a T by omega)
      rw [Nat.mul_succ] at hx; omega
    have eq : (∑ j ∈ range n, (T j + 3)) = n * (n + 5) / 2 := by omega
    have hz : mass p b a T = 0 := by omega
    rw [eq, hz, add_zero] at hc
    obtain ⟨hd, ht⟩ := hu.2 eq.le
    exact ⟨ch, hd, (accounting hb ha hs ch).1.mp hz, Nat.le_of_add_le_add_left hc, ht, inj⟩
  · rintro ⟨ch, hd, ht, hc, _, inj⟩
    refine ⟨inj, ch, ?_⟩
    have he : (∑ j ∈ range n, (T j + 3)) = ∑ j ∈ range n, (j + 3) := by
      exact_mod_cast hd (fun j => (j : ℤ) + 3)
    rw [(total_lower n T).1] at he
    rw [cost ch, he, (accounting hb ha hs ch).1.mpr ht, add_zero]
    exact Nat.add_le_add_left hc _

private theorem extract_layout {p b : ℕ} {a : List ℕ} (hb : 0 < b)
    (ha : ∀ i, 0 < a.get i) (hs : a.sum = p * (b + 1))
    (hf : MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible (makeShop p b a)) :
    Nonempty (Layout p b a) := by
  obtain ⟨T, ch, hd, ht, hc, hlt, inj⟩ := (optimal hb ha hs).mp hf
  refine ⟨fun q => T (q * b), fun q => T (p * b + q * b), fun i => T (offset p b a i),
    ?_, (complete_blocks hs ht).mp hd, hc⟩
  intro q hq
  have hn : p * stride b = 3 * (p * b) + p := by unfold stride; ring
  have hpb := Nat.mul_pos (show 0 < p by omega) hb
  have hq' := Nat.mul_lt_mul_of_pos_right hq hb
  have win (x : ℕ) (hx : x ≤ p * b) (h : Span T x (p * b)) :
      Window p b q (T (x + q * b)) := by
    have dist := (span_facts h).1
    have hu := dist (q * b) (p * b - 1) (by omega) (by omega)
    have hl := dist 0 (q * b) (by omega) hq'
    have he := hlt (x + (p * b - 1)) (by omega)
    unfold Window
    rw [show 3 * b * q = 3 * (q * b) by ring]
    omega
  refine ⟨by simpa using win 0 (by omega) ch.1, win _ le_rfl ch.2.1, ?_⟩
  intro he
  have := inj (q * b) (by omega) (p * b + q * b) (by omega) he
  omega

private theorem pack_times {p b : ℕ} {a : List ℕ} (h : Packed p b a) :
    ∃ u : Fin a.length → ℕ, ∀ f : ℕ → ℤ,
      (∑ i, run f (a.get i) (u i)) = ∑ q ∈ range p, run f (b + 1) (q * stride b) := by
  obtain ⟨bin, hb⟩ := h
  let len (S : Finset (Fin a.length)) (q : Fin p) := ∑ i ∈ S.filter (fun i => bin i = q), a.get i
  have aux (S : Finset (Fin a.length)) : ∃ u : Fin a.length → ℕ, ∀ f : ℕ → ℤ,
      (∑ i ∈ S, run f (a.get i) (u i)) = ∑ q, run f (len S q) (q.val * stride b) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp [run, len]⟩
    | @insert i S hi ih =>
      obtain ⟨u, hu⟩ := ih
      let v := (bin i).val * stride b + 3 * len S (bin i)
      let w := Function.update u i v
      refine ⟨w, fun f => ?_⟩
      have h1 (q : Fin p) : run f (len (insert i S) q) (q.val * stride b) =
          (if bin i = q then run f (a.get i) v else 0) + run f (len S q) (q.val * stride b) := by
        by_cases e : bin i = q
        · subst q
          have el : len (insert i S) (bin i) = len S (bin i) + a.get i := by
            simp [len, filter_insert, hi, add_comm]
          rw [el, ite_eq_left rfl, add_comm (run f (a.get i) v)]
          unfold run v
          rw [sum_range_add]
          simp [mul_add, add_assoc]
        · simp [len, filter_insert, e]
      have h2 : (∑ j ∈ S, run f (a.get j) (w j)) = ∑ j ∈ S, run f (a.get j) (u j) := by
        refine sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := by rintro rfl; contradiction
        simp [w, hji]
      rw [sum_insert hi, h2, hu]
      simp_rw [h1, sum_add_distrib]
      simp [w]
  obtain ⟨u, hu⟩ := aux univ
  refine ⟨u, fun f => ?_⟩
  rw [hu, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun q _ => by rw [show len univ q = b + 1 from hb q]

private theorem place_jobs {p b : ℕ} {a : List ℕ} (hb : 0 < b)
    (u : Fin a.length → ℕ) (ha : ∀ i, 0 < a.get i) :
    ∃ T : ℕ → ℕ, chains p b a T ∧ Each p b a (Tight T) ∧
      (∀ q < p, T (q * b) = q * stride b + 1 ∧ T (p * b + q * b) = q * stride b + 2) ∧
      (∀ i : Fin a.length, T (offset p b a i) = u i) := by
  classical
  let item (j : ℕ) (i : Fin a.length) := offset p b a i ≤ j ∧ j < offset p b a i + a.get i
  have sep (i k : Fin a.length) (hi : i < k) : offset p b a i + a.get i ≤ offset p b a k := by
    have h : i.val + 1 ≤ k.val := hi
    have hsum : (a.take (i.val + 1)).sum ≤ (a.take k.val).sum := by
      have e := List.take_append_drop (i.val + 1) (a.take k.val)
      rw [List.take_take, min_eq_left h] at e
      have h' := congrArg List.sum e
      rw [List.sum_append] at h'; omega
    rw [List.take_succ_eq_append_getElem i.isLt, List.sum_append, List.sum_singleton] at hsum
    unfold offset; simp only [List.get_eq_getElem]; omega
  let W (j : ℕ) := if h : ∃ i, item j i then
      u h.choose + 3 * (j - offset p b a h.choose) else 0
  let T (j : ℕ) := if j < p * b then 3 * j + j / b + 1 else
    if j < 2 * (p * b) then 3 * (j - p * b) + (j - p * b) / b + 2 else W j
  have it (i : Fin a.length) (k : ℕ) (hk : k < a.get i) :
      T (offset p b a i + k) = u i + 3 * k := by
    let j := offset p b a i + k
    have lo : 2 * (p * b) ≤ j := by unfold j offset; omega
    have H : ∃ r, item j r := ⟨i, by unfold item j; omega⟩
    have eq : H.choose = i := by
      have hc := H.choose_spec
      unfold item j at hc
      rcases lt_trichotomy H.choose i with h|h|h
      · have := sep _ _ h; omega
      · exact h
      · have := sep _ _ h; omega
    change T j = _
    rw [show T j = W j by simp [T, show ¬ j < p * b by omega, show ¬ j < 2 * (p * b) by omega]]
    unfold W
    rw [dite_eq_left H, eq]
    simp [j]
  have sk (j : ℕ) (hj : j < p * b) :
      T j = 3 * j + j / b + 1 ∧ T (p * b + j) = 3 * j + j / b + 2 := by
    simp [T, hj, show ¬p * b + j < p * b by omega, show p * b + j < 2 * (p * b) by omega]
  have sk' (q : ℕ) (hq : q < p) (k : ℕ) (hk : k < b) :
      T (q*b+k) = q*stride b+1+3*k ∧ T (p*b+q*b+k) = q*stride b+2+3*k := by
    have h := Nat.mul_le_mul_right b (show q + 1 ≤ p from hq)
    rw [Nat.succ_mul] at h
    obtain ⟨e1, e2⟩ := sk (q * b + k) (by omega)
    have div : (q * b + k) / b = q := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hk, zero_add]
    rw [e1, add_assoc (p * b), e2, div]; unfold stride; constructor <;> ring
  have head (q : ℕ) (hq : q < p) : T (q*b) = q*stride b+1 ∧ T (p*b+q*b) = q*stride b+2 :=
    by simpa using sk' q hq 0 hb
  have head' (i : Fin a.length) : T (offset p b a i) = u i := by simpa using it i 0 (ha i)
  have chs (j : ℕ) (hj : j + 1 < p * b) :
      T j + 3 ≤ T (j + 1) ∧ T (p * b + j) + 3 ≤ T (p * b + j + 1) := by
    obtain ⟨s, t⟩ := sk j (by omega)
    obtain ⟨s', t'⟩ := sk (j + 1) hj
    rw [add_assoc (p * b), s, t, s', t']
    have : j / b ≤ (j + 1) / b := Nat.div_le_div_right (by omega)
    omega
  refine ⟨T, ⟨fun j hj => by simpa using (chs j hj).1, fun j hj => (chs j hj).2, ?_⟩,
    ⟨?_, ?_⟩, head, head'⟩
  · intro i j hj
    rw [add_assoc, it i j (by omega), it i (j + 1) hj]; omega
  · intro q hq
    obtain ⟨e1, e2⟩ := head q hq
    constructor <;> intro k hk
    · rw [e1]; exact (sk' q hq k hk).1
    · rw [e2]; exact (sk' q hq k hk).2
  · intro i k hk
    rw [it i k hk, head']

private theorem realise {p b : ℕ} {a : List ℕ} (hb : 0 < b)
    (ha : ∀ i, 0 < a.get i) (hs : a.sum = p * (b + 1)) (h : Packed p b a) :
    MPTFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible (makeShop p b a) := by
  classical
  obtain ⟨u, hu⟩ := pack_times h
  obtain ⟨T, ch, ht, hq, hi⟩ := place_jobs hb u ha
  let n := p * stride b
  have hd : Dense n T := by
    apply (complete_blocks hs ht).mpr
    intro f
    simp_rw [hi]
    rw [hu, ← ideal p b]
    congr 1
    refine sum_congr rfl fun q hm => ?_
    obtain ⟨hq1, hq2⟩ := hq q (mem_range.mp hm)
    rw [hq1, hq2]
  have sub : range n ⊆ (range n).image T := by
    intro j hj
    by_contra he
    have ho := hd (fun k => if j = k then 1 else 0)
    have h0 : (∑ k ∈ range n, if j = T k then (1 : ℤ) else 0) = 0 := by
      refine sum_eq_zero fun k hk => ite_eq_right (fun e => he ?_)
      exact mem_image.mpr ⟨k, hk, e.symm⟩
    rw [h0, sum_ite_eq, ite_eq_left hj] at ho
    contradiction
  have eq := eq_of_subset_of_card_le sub card_image_le
  have hinj : Set.InjOn T (range n : Finset ℕ) := card_image_iff.mp (congrArg card eq.symm)
  refine (optimal hb ha hs).mpr ⟨T, ch, hd, ht, ?_, ?_, ?_⟩
  · refine le_of_eq (sum_congr rfl fun q hmem => ?_)
    obtain ⟨h1, h2⟩ := hq q (mem_range.mp hmem)
    rw [h1, h2]; ring
  · intro i hi
    exact mem_range.mp (show T i ∈ range n by rw [eq]; exact mem_image_of_mem _ (mem_range.mpr hi))
  · intro i hi j hj he
    exact hinj (mem_range.mpr hi) (mem_range.mpr hj) he

private theorem shop_spec (p B : ℕ) (as : List ℕ) (hn : as.length = 3 * p)
    (hs : as.sum = p * B) :
    let b := capacity p B - 1
    let a := sizes p B as
    WellFormed (shop p B as) ∧ 0 < b ∧ scale p ∣ b + 1 ∧ (∀ i, 0 < a.get i) ∧
      (∀ i, scale p ∣ a.get i) ∧ a.sum = p * (b + 1) ∧ (Triples p B as ↔ Packed p b a) := by
  dsimp only
  have hpL : 0 < scale p := by unfold scale; omega
  have hpD : p * B < pad p B := by unfold pad; omega
  have hpB : B < pad p B := by unfold pad; omega
  have hcap : 2 ≤ capacity p B := by
    unfold capacity
    have := Nat.mul_le_mul_left (scale p) (show 2 ≤ 3 * pad p B + B by omega)
    omega
  have hsub : capacity p B - 1 + 1 = capacity p B := by omega
  have hsum : (sizes p B as).sum = p * (capacity p B - 1 + 1) := by
    rw [hsub]
    have sum (l : List ℕ) : (sizes p B l).sum = scale p * (l.length * pad p B + l.sum) := by
      induction l with
      | nil => simp [sizes]
      | cons x l ih =>
        change scale p * (pad p B + x) + (sizes p B l).sum = _
        rw [ih, List.length_cons, List.sum_cons]; ring
    rw [sum, hn, hs, capacity]; ring
  have hc := data_spec hsum (goalCost p (capacity p B - 1) + 1)
  have hwf : WellFormed (shop p B as) := by
    refine ⟨⟨by simp [shop, makeShop, stages], by simp [shop, makeShop, stages], ?_⟩, ?_⟩
    · change (stages.map List.toFinset).Nodup
      decide
    · change F3UnitChainsLateJobs.ChainsWellFormed (weights p _ (sizes p B as) _).length _
      rw [hc.1]; exact hc.2.1
  refine ⟨hwf, by omega, by rw [hsub]; exact dvd_mul_right _ _, ?_, ?_, hsum, ?_⟩
  · intro i
    unfold sizes at *; rw [List.get_eq_getElem, List.getElem_map]
    exact Nat.mul_pos hpL (by omega)
  · intro i
    unfold sizes at *; rw [List.get_eq_getElem, List.getElem_map]
    exact dvd_mul_right _ _
  · let e : Fin as.length ≃ Fin (sizes p B as).length := finCongr (by simp [sizes])
    have ev (i : Fin as.length) : (sizes p B as).get (e i) = scale p * (pad p B + as[i.val]) := by
      unfold sizes at *; rw [List.get_eq_getElem, List.getElem_map]; rfl
    have aux (s : Finset (Fin as.length)) :
        (∑ i ∈ s, scale p * (pad p B + as[i.val])) = capacity p B ↔
        s.card = 3 ∧ (∑ i ∈ s, as[i.val]) = B := by
      rw [← mul_sum, capacity, Nat.mul_right_inj hpL.ne', sum_add_distrib, sum_const, smul_eq_mul]
      have hle : (∑ i ∈ s, as[i.val]) ≤ p * B := by
        have ht : (∑ i : Fin as.length, as[i.val]) = p * B := by
          change (∑ i, as.get i) = _
          rw [← List.sum_ofFn, List.ofFn_get, hs]
        exact (sum_le_sum_of_subset (subset_univ _)).trans_eq ht
      constructor
      · intro he
        have hl : 3 ≤ s.card := by
          by_contra! hh; have := Nat.mul_le_mul_right (pad p B) (show s.card ≤ 2 by omega); omega
        have hu : s.card ≤ 3 := by
          by_contra! hh; have := Nat.mul_le_mul_right (pad p B) (show 4 ≤ s.card by omega); omega
        have heq : s.card = 3 := by omega
        rw [heq] at he; exact ⟨heq, by omega⟩
      · rintro ⟨he, hv⟩; rw [he, hv]
    have check (g : Fin (sizes p B as).length → Fin p) (q : Fin p) :
        (∑ i ∈ univ.filter (fun i => g i = q), (sizes p B as).get i) = capacity p B - 1 + 1 ↔
        (univ.filter fun i => g (e i) = q).card = 3 ∧
          (∑ i ∈ univ.filter (fun i => g (e i) = q), as.get i) = B := by
      rw [hsub, sum_filter, ← e.sum_comp, ← sum_filter]
      simp_rw [ev]
      exact aux _
    constructor
    · rintro ⟨g, hg, he⟩
      refine ⟨g ∘ e.symm, fun q => (check _ q).mpr ?_⟩
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using And.intro (hg q) (he q)
    · rintro ⟨g, hg⟩
      exact ⟨g ∘ e, fun q => ((check g q).mp (hg q)).1, fun q => ((check g q).mp (hg q)).2⟩

private theorem triples_iff (as : List ℕ) (B : ℕ) :
    ThreePartitionFeasible (as, B) ↔ Triples (as.length / 3) B as := by
  have sum_const_zero_or_one {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
      (∑ i ∈ s, if P i then (1 : ℕ) else 0) = (s.filter P).card := by simp
  let p := as.length / 3
  have check (l : List ℕ) (g : Fin as.length → Fin p)
      (hg : ∀ i : Fin as.length, l.getD i.val 0 = (g i).val) (q : Fin p) :
      ((List.range as.length).filter (fun j => l.getD j 0 == q.val)).length =
        (univ.filter fun i => g i = q).card ∧
      (∑ j ∈ range as.length, if l.getD j 0 = q.val then as.getD j 0 else 0) =
        ∑ i ∈ univ.filter (fun i => g i = q), as.get i := by
    constructor
    · rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
      have E : ((List.range as.length).filter (fun j => l.getD j 0 == q.val)).toFinset =
          (range as.length).filter (fun j => l.getD j 0 = q.val) := by ext j; simp
      rw [E, ← sum_const_zero_or_one, ← sum_const_zero_or_one, ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ => by rw [hg i]; simp [Fin.val_inj]
    · rw [sum_filter, ← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ => by rw [hg i]; simp [Fin.val_inj, List.getD]
  constructor
  · rintro ⟨l, _, hl, ht⟩
    let g (i : Fin as.length) : Fin p := ⟨l.getD i 0, hl i i.isLt⟩
    have H (q : Fin p) := check l g (fun _ => rfl) q
    exact ⟨g, fun q => (H q).1.symm.trans (ht q q.isLt).1,
      fun q => (H q).2.symm.trans (ht q q.isLt).2⟩
  · rintro ⟨g, hg, ht⟩
    let l := List.ofFn fun i => (g i).val
    have hl (i : Fin as.length) : l.getD i.val 0 = (g i).val := by simp [l, List.getD]
    refine ⟨l, by simp [l], fun j hj => (hl ⟨j, hj⟩).trans_lt (g ⟨j, hj⟩).isLt, ?_⟩
    intro j hj
    let q : Fin p := ⟨j, hj⟩
    exact ⟨(check l g hl q).1.trans (hg q), (check l g hl q).2.trans (ht q)⟩

private def valid (i : ThreePartitionInstance) :=
  decide (i.1.length % 3 = 0) && decide (i.1.sum = i.1.length / 3 * i.2)

private def compileInst (i : ThreePartitionInstance) : Inst :=
  if valid i then shop (i.1.length / 3) i.2 i.1 else ([], [], [], 0)

private def readInst (x : List Bool) :=
  (bitDecode (α := ThreePartitionInstance) x).elim ([0], 0) id

private theorem correct (x : List Bool) :
    threePartitionDec x = mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec
      (bitEncode (compileInst (readInst x))) := by
  classical
  have no : mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode
      (([], [], [], 0) : Inst)) = false := by
    simp [mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec, WellFormed,
      MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed]
  unfold threePartitionDec readInst
  cases hx : bitDecode (α := ThreePartitionInstance) x with
  | none => exact no.symm
  | some i =>
    obtain ⟨as, B⟩ := i
    change decide (ThreePartition.WellFormed (as, B) ∧ ThreePartitionFeasible (as, B)) =
      mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec (bitEncode (compileInst (as, B)))
    rw [Bool.eq_iff_iff, decide_eq_true_iff, triples_iff]
    let p := as.length / 3
    have tot (h : Triples p B as) : as.sum = p * B := by
      obtain ⟨g, _, hg⟩ := h
      have hsum := sum_congr (s₁ := univ) rfl (fun q _ => hg q)
      rw [sum_fiberwise _ g, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        ← List.sum_ofFn, List.ofFn_get] at hsum
      exact hsum
    unfold compileInst
    split
    next h =>
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hw, hb, hdb, ha, hda, hsa, he⟩ := shop_spec p B as (by unfold p; omega) h.2
      simp only [mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec, bitDecode_bitEncode,
        decide_eq_true_iff]
      rw [and_iff_right (show ThreePartition.WellFormed (as, B) from h.1), he, and_iff_right hw]
      refine ⟨realise hb ha hsa, fun hf => ?_⟩
      obtain ⟨L⟩ := extract_layout hb ha hsa hf
      exact decode_layout L hb ha (pin L hdb hda)
    next h =>
      rw [no]
      simp only [Bool.false_eq_true, iff_false]
      intro he
      apply h
      simp only [valid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨he.1, tot he.2⟩

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.BinaryNatEncoding (length_bitEncode)

private theorem raw_sum : PolyRaw (fun l : List ℕ => l.sum) := by
  have h : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := BinaryNatArith.natAdd_raw
  have add (c a : ℕ) : (c + a).size ≤ c.size + a.size + 1 := by
    apply Nat.size_le.mpr
    rw [pow_succ, mul_two]
    have hl : c.size ≤ c.size + a.size := by omega
    have hr : a.size ≤ c.size + a.size := by omega
    have := Nat.size_le.mp hl
    have := Nat.size_le.mp hr
    omega
  have bound (c : ℕ) (l : List ℕ) :
      (l.foldl (fun x y => x + y) c).size ≤ c.size + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit]
      have he := ih (c + a)
      have := add c a
      rw [length_bitEncode]; omega
  have hf := PolyRaw.foldl h Polynomial.X (by
    intro c l
    rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit,
      length_bitEncode, length_bitEncode]
    change (l.foldl (fun x y => x + y) c).size ≤ _
    have := bound c l; omega)
  exact (((PolyRaw.const 0).pair PolyRaw.id).comp hf).congr fun _ => List.sum_eq_foldl.symm

section Compiler
variable {α : Type} [BitstringEncoding α]

-- For lists generated by the compiler we need bounds on values, not just their bit sizes.
private def Unary (g : α → ℕ) := PolyRaw (fun x => List.range (g x))

private theorem Unary.raw {g : α → ℕ} (h : Unary g) : PolyRaw g :=
  (PolyRaw.comp h PolyRaw.length).congr fun _ => List.length_range

private theorem Unary.of_le {f g : α → ℕ} (h : Unary g) (hf : PolyRaw f)
    (le : ∀ a, f a ≤ g a) : Unary f :=
  (PolyRaw.take_comp (l := fun a => List.range (g a)) h hf).congr fun x => by
    rw [List.take_range, min_eq_left (le x)]

private theorem Unary.c (n : ℕ) : Unary (fun _ : α => n) := PolyRaw.const _

private theorem Unary.add {f g : α → ℕ} (h : Unary f) (k : Unary g) : Unary (fun a => f a + g a) :=
  ((PolyRaw.append h k).comp PolyRaw.rangeLength).congr fun a => by simp

private theorem Unary.lift {β : Type} [BitstringEncoding β] {g : α → ℕ} (h : Unary g) :
    Unary (fun t : α × β => g t.1) :=
  PolyRaw.comp (g := fun x => List.range (g x)) PolyRaw.fst h

private theorem Unary.mul {f g : α → ℕ} (h : Unary f) (k : Unary g) : Unary (fun a => f a * g a) :=
  ((PolyRaw.listFlatMap (h := fun a => List.range (f a)) (f := fun a _ => List.range (g a)) h
    k.lift).comp PolyRaw.rangeLength).congr fun a => by
      simp [List.length_flatMap, List.map_const', List.sum_replicate]

private theorem raw_block {A c l : α → ℕ} (hA : PolyRaw A) (hc : PolyRaw c) (hl : Unary l) :
    PolyRaw (fun x => block (A x) (c x) (l x)) := by
  have h0 : PolyRaw (fun t : α × ℕ => decide (t.2 = 0)) :=
    (PolyRaw.snd.pair (PolyRaw.const 0)).comp PolyRaw.natEq
  have h1 : PolyRaw (fun t : α × ℕ => decide (t.2 + 1 = l t.1)) :=
    ((PolyRaw.snd.comp PolyRaw.succ).pair (PolyRaw.fst.comp hl.raw)).comp PolyRaw.natEq
  have h := (h0.ite (PolyRaw.fst.comp hc) (PolyRaw.fst.comp hA)).natAdd
    (h1.ite (PolyRaw.fst.comp hA) (PolyRaw.const 0))
  unfold block
  refine PolyRaw.listMap (h := fun x => List.range (l x))
    (f := fun x j => (if j = 0 then c x else A x) + if j + 1 = l x then A x else 0) hl ?_
  exact h.congr fun _ => by simp

private theorem raw_cost {p b : α → ℕ} (hp : Unary p) (hb : PolyRaw b) :
    PolyRaw (fun x => goalCost (p x) (b x)) := by
  let term (x : α) (j : ℕ) := bonus j * (2 * (j * stride (b x)) + 9)
  have term_poly : PolyRaw (fun t : α × ℕ => term t.1 t.2) := by
    have s : PolyRaw (fun t : α × ℕ => stride (b t.1)) :=
      ((PolyRaw.const 3).natMul (PolyRaw.fst.comp hb)).natAdd (PolyRaw.const 1)
    exact (((PolyRaw.const 4).natMul PolyRaw.snd).natAdd (PolyRaw.const 3)).natMul
      (((PolyRaw.const 2).natMul (PolyRaw.snd.natMul s)).natAdd (PolyRaw.const 9))
  refine ((PolyRaw.listMap (h := fun x => List.range (p x)) (f := term) hp term_poly).comp
    raw_sum).congr fun x => ?_
  have er : (List.range (p x)).toFinset = range (p x) := by ext; simp
  simpa [term, goalCost, er] using (List.sum_toFinset (term x) (List.nodup_range (n := p x))).symm

private theorem raw_weights {p b A : α → ℕ} {a : α → List ℕ} (hp : Unary p) (hb : Unary b)
    (hA : PolyRaw A) (ha : PolyRaw a) (hl : Unary (fun t : α × ℕ => (a t.1).getD t.2 0)) :
    PolyRaw (fun x => weights (p x) (b x) (a x) (A x)) := by
  have sk : PolyRaw (fun x => (List.range (p x)).flatMap fun q => block (A x) (bonus q) (b x)) := by
    refine PolyRaw.listFlatMap (h := fun x => List.range (p x))
      (f := fun x q => block (A x) (bonus q) (b x)) hp ?_
    exact raw_block (PolyRaw.fst.comp hA)
      (((PolyRaw.const 4).natMul PolyRaw.snd).natAdd (PolyRaw.const 3)) hb.lift
  have its := PolyRaw.listFlatMap (h := fun x => List.range (a x).length)
    (f := fun x i => block (A x) 0 ((a x).getD i 0)) (ha.comp PolyRaw.rangeLength)
    (raw_block (PolyRaw.fst.comp hA) (PolyRaw.const 0) hl)
  refine ((sk.append sk).append its).congr fun x => ?_
  have eq : (List.range (a x).length).map (fun i => (a x).getD i 0) = a x := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp [List.getD, h2]
  have aux := congrArg (List.flatMap (block (A x) 0)) eq
  rw [List.flatMap_map] at aux
  unfold weights
  exact congrArg (_ ++ ·) aux

private def arcList (s l : ℕ) := (List.range (l - 1)).map fun i => s + i

private theorem raw_arcs {s l : α → ℕ} (hs : PolyRaw s) (hl : Unary l) :
    PolyRaw (fun x => arcList (s x) (l x)) := by
  have h : Unary (fun x => l x - 1) := hl.of_le (hl.raw.natSub (PolyRaw.const 1))
    (fun x => Nat.sub_le _ _)
  exact PolyRaw.listMap (h := fun x => List.range (l x - 1)) (f := fun x i => s x + i) h
    ((PolyRaw.fst.comp hs).natAdd PolyRaw.snd)

private theorem raw_links {p b : α → ℕ} {a : α → List ℕ} (hp : Unary p) (hb : Unary b)
    (ha : PolyRaw a) (hl : Unary (fun t : α × ℕ => (a t.1).getD t.2 0)) :
    PolyRaw (fun x => links (p x) (b x) (a x)) := by
  have hpb := hp.mul hb
  have hn : Unary (fun x => p x * stride (b x)) := hp.mul (((Unary.c 3).mul hb).add (Unary.c 1))
  have ho : PolyRaw (fun t : α × ℕ => offset (p t.1) (b t.1) (a t.1) t.2) := by
    have ht : PolyRaw (fun t : α × ℕ => ((a t.1).take t.2).sum) :=
      ((PolyRaw.fst.comp ha).take_comp PolyRaw.snd).comp raw_sum
    exact ((PolyRaw.const 2).natMul (PolyRaw.fst.comp hpb.raw)).natAdd ht
  have hi := PolyRaw.listFlatMap (h := fun x => List.range (a x).length)
    (f := fun x i => arcList (offset (p x) (b x) (a x) i) ((a x).getD i 0))
    (ha.comp PolyRaw.rangeLength) (raw_arcs ho hl)
  let source (x : α) := arcList 0 (p x * b x) ++ arcList (p x * b x) (p x * b x) ++
    (List.range (a x).length).flatMap fun i => arcList (offset (p x) (b x) (a x) i) ((a x).getD i 0)
  have hs : PolyRaw source := ((raw_arcs (PolyRaw.const 0) hpb).append
    (raw_arcs hpb.raw hpb)).append hi
  have hc : PolyRaw (fun t : α × ℕ => (source t.1).contains t.2) := by
    refine (PolyRaw.decide_mem (f := fun t : α × ℕ => t.2) PolyRaw.snd
      (PolyRaw.fst.comp hs)).congr fun t => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_iff, List.contains_iff_mem]
  have he := PolyRaw.filter_comp (l := fun x => List.range (p x * stride (b x)))
    (p := fun x i => (source x).contains i) hn hc
  exact PolyRaw.listMap (h := fun x => (List.range (p x * stride (b x))).filter
    (fun i => (source x).contains i)) (f := fun _ i => (i, i + 1)) he
    (PolyRaw.snd.pair (PolyRaw.snd.comp PolyRaw.succ))

private theorem raw_make {p b : α → ℕ} {a : α → List ℕ} (hp : Unary p) (hb : Unary b)
    (ha : PolyRaw a) (hl : Unary (fun t : α × ℕ => (a t.1).getD t.2 0)) :
    PolyRaw (fun x => makeShop (p x) (b x) (a x)) := by
  have hG := raw_cost hp hb.raw
  have hA := hG.natAdd (PolyRaw.const 1)
  have hn : PolyRaw (fun x => p x * stride (b x)) :=
    hp.raw.natMul (((PolyRaw.const 3).natMul hb.raw).natAdd (PolyRaw.const 1))
  have h0 := (hn.natMul (hn.natAdd (PolyRaw.const 5))).natDiv (PolyRaw.const 2)
  have h1 := ((PolyRaw.const 2).natMul hp.raw).natAdd (ha.comp PolyRaw.length)
  have hK : PolyRaw (fun x => bound (p x) (b x) (a x).length) :=
    (hA.natMul (h0.natAdd ((PolyRaw.const 3).natMul (hn.natSub h1)))).natAdd hG
  exact (PolyRaw.const stages).pair ((raw_weights hp hb hA ha hl).pair
    ((raw_links hp hb ha hl).pair hK))

end Compiler

private theorem compile_poly (f : List Bool → List Bool) (hf : IsPolyTime f)
    (r : Polynomial ℕ) (hr : ∀ x (i : ThreePartitionInstance), bitDecode (f x) = some i →
      (∀ a ∈ i.1, a ≤ r.eval x.length) ∧ i.2 ≤ r.eval x.length) :
    IsPolyTime (fun x => bitEncode (compileInst (readInst (f x)))) := by
  let I (x : List Bool) := readInst (f x)
  let as (x : List Bool) := (I x).1
  let B (x : List Bool) := (I x).2
  let p (x : List Bool) := (as x).length / 3
  let a (x : List Bool) := sizes (p x) (B x) (as x)
  let b (x : List Bool) := capacity (p x) (B x) - 1
  have hI : PolyRaw I := by
    have hd : IsPolyTime readInst := PolyRaw.decodeElim
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
      PolyRaw.id ([0], 0)
    exact PolyRaw.of_bits (hf.comp hd)
  have hbounds (x : List Bool) : (∀ j ∈ as x, j ≤ r.eval x.length) ∧ B x ≤ r.eval x.length := by
    unfold as B I readInst
    cases h : bitDecode (α := ThreePartitionInstance) (f x) with
    | none => simp
    | some i => exact hr x i h
  have hU : Unary (fun x : List Bool => r.eval x.length) := by
    have H := PolyRaw.of_bits (polyReplicate r)
    exact (H.comp PolyRaw.rangeLength).congr fun x => by simp
  have has : PolyRaw as := hI.comp PolyRaw.fst
  have hlen : Unary (fun x => (as x).length) := has.comp PolyRaw.rangeLength
  have hp : Unary p := hlen.of_le (hlen.raw.natDiv (PolyRaw.const 3)) (fun _ => Nat.div_le_self _ _)
  have hB : Unary B := hU.of_le (hI.comp PolyRaw.snd) (fun x => (hbounds x).2)
  have hScale : Unary (fun x => scale (p x)) := ((Unary.c 4).mul hp).add (Unary.c 10)
  have hPad : Unary (fun x => pad (p x) (B x)) := ((hp.mul hB).add hB).add (Unary.c 1)
  have hCap : Unary (fun x => capacity (p x) (B x)) :=
    hScale.mul (((Unary.c 3).mul hPad).add hB)
  have hb : Unary b := hCap.of_le (hCap.raw.natSub (PolyRaw.const 1)) (fun _ => Nat.sub_le _ _)
  have ha : PolyRaw a := by
    refine PolyRaw.listMap (h := as) (f := fun x k => scale (p x) * (pad (p x) (B x) + k)) has ?_
    exact (PolyRaw.fst.comp hScale.raw).natMul ((PolyRaw.fst.comp hPad.raw).natAdd PolyRaw.snd)
  have hl : Unary (fun t : List Bool × ℕ => (a t.1).getD t.2 0) := by
    apply ((hScale.mul (hPad.add hU)).lift).of_le
    · exact (PolyRaw.fst.comp ha).getD_comp PolyRaw.snd 0
    rintro ⟨x, i⟩
    change (a x).getD i 0 ≤ scale (p x) * (pad (p x) (B x) + r.eval x.length)
    by_cases hi : i < (a x).length
    · rw [List.getD_eq_getElem _ _ hi]
      have hm : (a x)[i] ∈ a x := List.getElem_mem hi
      obtain ⟨k, hk, e⟩ := List.mem_map.mp hm
      rw [← e]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left ((hbounds x).1 k hk) _)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Nat.zero_le _
  have hmod : PolyRaw (fun x => (as x).length % 3) :=
    (hlen.raw.pair (PolyRaw.const 3)).comp (show PolyRaw (fun t : ℕ × ℕ => t.1 % t.2) from
      BinaryNatArith.natMod_raw)
  have hv : PolyRaw (fun x => valid (I x)) :=
    PolyRaw.boolOp (· && ·) ((hmod.pair (PolyRaw.const 0)).comp PolyRaw.natEq)
      (((has.comp raw_sum).pair (hp.raw.natMul hB.raw)).comp PolyRaw.natEq)
  have hfinal : PolyRaw (fun x => compileInst (I x)) :=
    hv.ite (raw_make hp hb ha hl) (PolyRaw.const (([], [], [], 0) : Inst))
  exact hfinal.isPolyTime.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to MPT FLOW SHOP FMPT2|chains;p_ij=1|Σw_iC_i.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Tanaev, Sotskov and Strusevich (1994), as recorded in the
Brucker-Knust classification (with the special case `F2|p_ij=1;chains|Σw_iC_i`); Brucker (2007),
Chapter 11 (model). -/
public theorem satDec_polyManyOneRed_mptFlowShopTwoMachinesUnitChainsWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec mptFlowShopTwoMachinesUnitChainsWeightedCompletionDec := by
  obtain ⟨f,hf,he,r,hr⟩ := ThreePartition.satDec_polyManyOneRed_threePartition_bounded
  exact ⟨_, compile_poly f hf r hr, fun x => (he x).trans (correct (f x))⟩

end MetaMathlibExt.Complexity.NPComplete.MPTFlowShopTwoMachinesUnitChainsWeightedCompletion
