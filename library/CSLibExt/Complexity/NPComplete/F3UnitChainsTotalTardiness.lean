/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.F3UnitChainsTotalTardinessDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to total tardiness in the three-machine unit flow shop with chains

`satDec_polyManyOneRed_f3UnitChainsTotalTardiness` reduces through independent set.
Each vertex has a chain with a pair of jobs for each edge. The edge deadline allows
only one selected endpoint. A block of independent jobs separates the selected chains
from the remaining chains, which run in triples. A lower bound on the cost of filling
the time slots forces every selected chain to meet its edge deadlines.

## Source

P. Brucker and S. Knust, "Complexity results for single-machine problems with positive
finish-start time-lags", *Computing* 63 (1999), 299–316; recorded as strongly NP-hard
in P. Brucker and S. Knust, *Complexity results for scheduling problems* (University of
Osnabrück), class "Flow-shop problems without preemption", problem `F3|p_ij=1;chains|ΣT_i`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness

open Finset BitstringEncoding ComplexityTheory

private structure Data where
  n : ℕ
  k : ℕ
  es : List (ℕ × ℕ)

namespace Data

variable (g : Data)

-- Each of the V chains has width w. The first D slots hold k chains, followed by R
-- independent jobs. The extra chains make the remaining count a multiple of three.
private def w := 2 * g.es.length + 5
private def V := g.k + 3 * (g.n - g.k)
private def D := g.k * g.w
private def R :=
  g.k * (g.es.length * g.es.length + 6 * g.es.length + 5) + 2 * g.es.length + 6
private def B := g.D + g.R
private def N := g.V * g.w + g.R

private theorem width : 5 ≤ g.w := by unfold w; omega
private theorem count : g.N = g.B + 3 * (g.n - g.k) * g.w := by
  unfold N B D V
  ring

-- Start times on the first machine are numbered from zero. A slot t completes at t + 3.
private def base (t : ℕ) := t + 1 - g.D
private def rebate (t : ℕ) := t + 1 - g.B
private def price (t : ℕ) := g.w * g.base t - g.rebate t
private def budget :=
  (g.w * ((g.N - g.D) * (g.N - g.D + 1) / 2) -
    (g.N - g.B) * (g.N - g.B + 1) / 2) / g.w

private theorem balance (t : ℕ) : g.price t + g.rebate t = g.w * g.base t := by
  apply Nat.sub_add_cancel
  have : g.rebate t ≤ g.base t := by unfold rebate B base; omega
  exact this.trans (Nat.le_mul_of_pos_left _ (by have := g.width; omega))

private theorem triangle (a b : ℕ) :
    ∑ t ∈ range a, (t + 1 - b) = (a - b) * (a - b + 1) / 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ih]
    by_cases h : a < b
    · simp [Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le h]
    · rw [show a + 1 - b = a - b + 1 by omega]
      generalize a - b = x
      rw [show (x + 1) * (x + 1 + 1) = x * (x + 1) + 2 * (x + 1) by ring]
      omega

private theorem budget_eq : g.budget = (∑ i ∈ range g.N, g.price i) / g.w := by
  have e := sum_congr (s₁ := range g.N) rfl (fun i _ => g.balance i)
  rw [sum_add_distrib, ← mul_sum] at e
  unfold rebate base at e
  rw [triangle, triangle] at e
  unfold budget
  rw [← e, Nat.add_sub_cancel]

private theorem price_lt {s t : ℕ} (hst : s < t) (ht : g.D ≤ t) :
    g.price s < g.price t := by
  have he := g.balance s
  have hf := g.balance t
  have hr : g.rebate t + g.base s ≤ g.rebate s + g.base t := by
    unfold rebate base B
    omega
  have hl : g.base s + 1 ≤ g.base t := by unfold base; omega
  have := Nat.mul_le_mul (show 2 ≤ g.w by have := g.width; omega)
    (le_refl (g.base t - g.base s))
  rw [Nat.mul_sub g.w] at this
  omega

private theorem slots {t : ℕ → ℕ} (hi : Set.InjOn t ↑(range g.N))
    (h : ∑ i ∈ range g.N, g.price (t i) ≤ ∑ i ∈ range g.N, g.price i) :
    (range g.N).image t = range g.N := by
  let A := (range g.N).image t
  let U := range g.N
  have hc : A.card = U.card := card_image_of_injOn hi
  have hs : ∑ i ∈ A, g.price i ≤ ∑ i ∈ U, g.price i := by
    simpa only [A, U, sum_image hi] using h
  have he : (A \ U).card = (U \ A).card := by
    rw [card_sdiff, card_sdiff, inter_comm, hc]
  by_contra hn
  have hp : (U \ A).Nonempty := by
    apply sdiff_nonempty.mpr
    exact fun hu => hn (eq_of_subset_of_card_le hu hc.le).symm
  have hd : g.D ≤ g.N := by rw [g.count]; unfold B; omega
  have h₁ : ∑ i ∈ U \ A, g.price i < ∑ _i ∈ U \ A, g.price g.N :=
    sum_lt_sum_of_nonempty hp fun i hi' => g.price_lt (mem_range.mp (mem_sdiff.mp hi').1) hd
  have h₂ : ∑ _i ∈ A \ U, g.price g.N ≤ ∑ i ∈ A \ U, g.price i := by
    apply sum_le_sum
    intro i hi'
    have hn' : g.N ≤ i := Nat.le_of_not_gt fun hh => (mem_sdiff.mp hi').2 (mem_range.mpr hh)
    rcases hn'.eq_or_lt with h' | h'
    · rw [h']
    exact (g.price_lt h' (hd.trans hn')).le
  rw [sum_const, he] at h₂
  rw [sum_const] at h₁
  have ha := sum_sdiff (f := g.price) (show A ∩ U ⊆ A from inter_subset_left)
  have hu := sum_sdiff (f := g.price) (show A ∩ U ⊆ U from inter_subset_right)
  rw [inter_comm, sdiff_inter_self_right] at ha
  rw [sdiff_inter_self_right] at hu
  rw [inter_comm] at hu
  omega

private def hit (v r : ℕ) : Bool :=
  ((g.es.drop r).take 1).any fun e => v == e.1 || v == e.2

private def cut (r : ℕ) := g.k * (4 + 2 * r) + 1

-- Subtract two from due dates to work on the first machine. The first two nontrivial
-- deadlines exclude extra chains from the selected set while keeping the same sum.
-- For edge r, an endpoint has one more job due by cut r than a nonendpoint.
private def due (v j : ℕ) : ℕ :=
  if j = 0 then g.N else
  if j = 1 then (if v < g.n then 2 * g.k else 0) else
  if j = 2 then (if v < g.n then 3 * g.k else 5 * g.k) else
  let r := (j - 3) / 2
  if r < g.es.length then
    if j = 3 + 2 * r + (if g.hit v r then 1 else 0) then g.cut r else g.D
  else g.D

private theorem edgeDue (v r b : ℕ) (hb : b ≤ 1) (hr : r < g.es.length) :
    g.due v (3 + 2 * r + b) =
      if b = (if g.hit v r then 1 else 0) then g.cut r else g.D := by
  simp only [due, ite_eq_right (show 3 + 2 * r + b ≠ 0 by omega),
    ite_eq_right (show 3 + 2 * r + b ≠ 1 by omega), ite_eq_right (show 3 + 2 * r + b ≠ 2 by omega),
    show (3 + 2 * r + b - 3) / 2 = r by omega, ite_eq_left hr, Nat.add_left_cancel_iff]

private theorem due_le (hk : 3 ≤ g.k) (v j : ℕ) (hj : 0 < j) : g.due v j ≤ g.D := by
  have h := Nat.mul_le_mul_left g.k g.width
  unfold due
  dsimp only
  split_ifs with a b c d e f i
  all_goals try unfold D; omega
  all_goals
    have h' := Nat.mul_le_mul_left g.k
      (show 4 + 2 * ((j - 3) / 2) + 1 ≤ g.w by unfold w; omega)
    rw [Nat.mul_succ] at h'
    unfold cut D
    omega

private theorem due_sum (v : ℕ) :
    (∑ j ∈ range g.w, g.due v j) + g.R =
      g.N + (g.w - 1) * g.D + 3 * (g.es.length + 2) := by
  have aux (m : ℕ) (hm : m ≤ g.es.length) :
      ∑ j ∈ range (3 + 2 * m), g.due v j =
        g.N + 5 * g.k + m * g.D + g.k * (m * m + 3 * m) + m := by
    induction m with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero, sum_range_succ, sum_range_zero, zero_add, zero_mul]
      by_cases hv : v < g.n <;> simp [due, hv]; ring
    | succ m ih =>
      rw [show 3 + 2 * (m + 1) = 3 + 2 * m + 1 + 1 by omega,
        sum_range_succ, sum_range_succ, ih (by omega),
        g.edgeDue v m 1 le_rfl hm, ← Nat.add_zero (3 + 2 * m),
        g.edgeDue v m 0 (by decide) hm]
      cases g.hit v m <;> simp [cut] <;> ring
  have last (b : ℕ) (hb : b ≤ 1) : g.due v (3 + 2 * g.es.length + b) = g.D := by
    unfold due
    dsimp only
    split_ifs <;> omega
  rw [show g.w = 3 + 2 * g.es.length + 1 + 1 by unfold w; omega, sum_range_succ,
    sum_range_succ, aux _ le_rfl, last 1 le_rfl, ← Nat.add_zero (3 + 2 * g.es.length),
    last 0 (by decide), Nat.add_sub_cancel]
  unfold R D w
  ring

private theorem lag_sum : (∑ j ∈ range g.w, 3 * j) = g.w * (3 * (g.es.length + 2)) := by
  rw [← mul_sum]
  have h := sum_range_id_mul_two g.w
  rw [show g.w - 1 = 2 * (g.es.length + 2) by unfold w; omega] at h
  nlinarith

private def cost (v j t : ℕ) := t + 1 - g.due v j

private def P (a : ℕ → ℕ) := ∑ j ∈ range g.w, g.price (a j)
private def C (v : ℕ) (a : ℕ → ℕ) := ∑ j ∈ range g.w, g.cost v j (a j)

-- On a late chain the first job is free up to N. All remaining jobs are tardy.
private theorem late (hk : 3 ≤ g.k) (v : ℕ) (a : ℕ → ℕ) (ha : g.D ≤ a 0)
    (hl : ∀ j < g.w, a 0 + 3 * j ≤ a j) :
    g.P a ≤ g.w * g.C v a ∧ (g.P a = g.w * g.C v a → g.B ≤ a 0 + 1) ∧
    (a 0 < g.N → g.B ≤ a 0 → (∀ j < g.w, a 0 + 3 * j = a j) →
      g.P a = g.w * g.C v a) := by
  let u j := g.base (a j)
  let z j := g.rebate (a j)
  let L := 3 * (g.es.length + 2)
  have hw := g.width
  have bal : g.P a + ∑ j ∈ range g.w, z j = g.w * ∑ j ∈ range g.w, u j := by
    unfold P
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => g.balance _
  have calcCost : g.C v a + g.base (a 0) + L =
      (∑ j ∈ range g.w, u j) + g.R + g.cost v 0 (a 0) := by
    have e : (∑ j ∈ range g.w, (g.cost v j (a j) + g.due v j)) + g.base (a 0) =
        (∑ j ∈ range g.w, (u j + g.D)) + g.N + g.cost v 0 (a 0) - g.D := by
      obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (show g.w ≠ 0 by omega)
      rw [hb, sum_range_succ', sum_range_succ']
      have he : ∑ j ∈ range b, (g.cost v (j + 1) (a (j + 1)) + g.due v (j + 1)) =
          ∑ j ∈ range b, (u (j + 1) + g.D) := by
        apply sum_congr rfl
        intro j hj
        have := hl (j + 1) (by have := mem_range.mp hj; omega)
        have := g.due_le hk v (j + 1) (by omega)
        unfold cost u base
        omega
      rw [he, show g.due v 0 = g.N by simp [due]]
      unfold u
      omega
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul] at e
    have hD : g.w * g.D = (g.w - 1) * g.D + g.D := by
      rw [← Nat.succ_mul, show (g.w - 1).succ = g.w by omega]
    have := g.due_sum v
    unfold C L
    omega
  have scale := congrArg (g.w * ·) calcCost
  change g.w * (_ + _ + L) = g.w * (_ + _ + _) at scale
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add g.w (_ + g.R), Nat.mul_add g.w _ g.R] at scale
  have ho (j : ℕ) (hj : j ∈ range g.w) : a 0 + 1 + 3 * j ≤ z j + g.B := by
    have := hl j (mem_range.mp hj)
    unfold z rebate
    omega
  have hs := sum_le_sum (s := range g.w) ho
  have hz : (∑ j ∈ range g.w, (a 0 + 1 + 3 * j)) = g.w * (a 0 + 1) + g.w * L := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, g.lag_sum]
  have hz' : (∑ j ∈ range g.w, (z j + g.B)) =
      (∑ j ∈ range g.w, z j) + g.w * g.B := by
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have hbase : g.w * (a 0 + 1) = g.w * g.base (a 0) + g.w * g.D := by
    unfold base
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : g.D ≤ a 0 + 1)]
  have hB : g.w * g.B = g.w * g.D + g.w * g.R := Nat.mul_add ..
  refine ⟨by omega, fun he => ?_, fun hn hb he => ?_⟩
  · have hx := (sum_eq_sum_iff_of_le ho).mp (by omega) 0 (mem_range.mpr (by omega))
    unfold z rebate at hx
    omega
  · have eq := sum_congr (s₁ := range g.w) rfl (show ∀ j ∈ range g.w,
        a 0 + 1 + 3 * j = z j + g.B from fun j hj => by
          have := he j (mem_range.mp hj)
          unfold z rebate
          omega)
    have hc : g.cost v 0 (a 0) = 0 := by simp [cost, due, Nat.sub_eq_zero_of_le hn]
    rw [hc, Nat.mul_zero] at scale
    omega

private theorem early (hk : 3 ≤ g.k) (v : ℕ) (a : ℕ → ℕ) (ha : a 0 < g.D) :
    g.P a ≤ g.w * g.C v a ∧
    (g.P a = g.w * g.C v a → ∀ j < g.w, g.due v j < g.D → a j < g.due v j) := by
  have hw := g.width
  have h (j : ℕ) : g.base (a j) ≤ g.cost v j (a j) := by
    unfold base cost
    by_cases hj : j = 0
    · subst j; omega
    have := g.due_le hk v j (by omega)
    omega
  have le (j : ℕ) (_ : j ∈ range g.w) : g.price (a j) ≤ g.w * g.cost v j (a j) :=
    (Nat.sub_le ..).trans (Nat.mul_le_mul_left _ (h j))
  unfold P C
  rw [mul_sum]
  refine ⟨sum_le_sum le, fun he j hj hd => ?_⟩
  have hj' := (sum_eq_sum_iff_of_le le).mp he j (mem_range.mpr hj)
  have hle : g.cost v j (a j) ≤ g.base (a j) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < g.w by omega)
    rw [← hj']
    exact Nat.sub_le ..
  unfold cost base at hle
  omega

private def date (i : ℕ) :=
  if i < g.V * g.w then g.due (i / g.w) (i % g.w) else g.D

private def link (i : ℕ) : Bool := decide (i % g.w + 1 < g.w)

private def arcs :=
  ((List.range (g.V * g.w)).filter g.link).map fun i => (i, i + 1)

private def shop : F3UnitChainsTotalTardinessInstance :=
  ((List.range g.N).map fun i => g.date i + 2, g.arcs, g.budget)

private theorem arc (i j : ℕ) :
    (i, j) ∈ g.arcs ↔ i < g.V * g.w ∧ i % g.w + 1 < g.w ∧ i + 1 = j := by
  simp [arcs, link, and_assoc]

private theorem wf : WellFormed g.shop := by
  have len : g.shop.1.length = g.N := by simp [shop]
  change F3UnitChainsLateJobs.ChainsWellFormed g.shop.1.length g.arcs
  rw [len]
  refine ⟨List.Nodup.map (fun _ _ h => (Prod.mk.inj h).1)
    (List.nodup_range.filter _), ?_, ?_, ?_, ?_⟩
  · rintro ⟨i,j⟩ h
    obtain ⟨hi, -, rfl⟩ := (g.arc ..).mp h
    have hr : 0 < g.R := by unfold R; omega
    dsimp [N]
    omega
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' e
    obtain ⟨-, -, rfl⟩ := (g.arc ..).mp h
    obtain ⟨-, -, rfl⟩ := (g.arc ..).mp h'
    exact congrArg (fun x => (x, x + 1)) e
  · rintro ⟨a,b⟩ h ⟨c,d⟩ h' e
    obtain ⟨-, -, rfl⟩ := (g.arc ..).mp h
    obtain ⟨-, -, rfl⟩ := (g.arc ..).mp h'
    exact congrArg (fun x => (x, x + 1)) (Nat.succ.inj e)
  · have lt {i j : ℕ} (h : Relation.TransGen (fun i j => (i, j) ∈ g.arcs) i j) :
        i < j := by
      induction h with
      | single h => have := ((g.arc ..).mp h).2.2; omega
      | tail _ h ih => have := ((g.arc ..).mp h).2.2; omega
    exact fun i h => (lt h).ne rfl

private def total (t : ℕ → ℕ) := ∑ i ∈ range g.N, (t i + 1 - g.date i)

private theorem schedule :
    F3UnitChainsTotalTardinessFeasible g.shop ↔
      ∃ t : ℕ → ℕ, Set.InjOn t ↑(range g.N) ∧
        (∀ i j, (i, j) ∈ g.arcs → t i + 3 ≤ t j) ∧ g.total t ≤ g.budget := by
  have len : g.shop.1.length = g.N := by simp [shop]
  have date (i : Fin g.shop.1.length) : g.shop.1.get i = g.date i + 2 := by
    rw [List.get_eq_getElem]
    simp [shop]
  constructor
  · rintro ⟨S, hs, hc⟩
    let t i := if h : i < g.shop.1.length then S ⟨i,h⟩ 0 else 0
    refine ⟨t, ?_, ?_, ?_⟩
    · intro i hi j hj e
      have hi' : i < g.shop.1.length := len.symm ▸ mem_range.mp hi
      have hj' : j < g.shop.1.length := len.symm ▸ mem_range.mp hj
      simp only [t, dite_eq_left hi', dite_eq_left hj'] at e
      by_contra h
      rcases hs.2.1 0 ⟨i,hi'⟩ ⟨j,hj'⟩ (fun he => h (congrArg Fin.val he)) with h' | h' <;>
        omega
    · intro i j hij
      obtain ⟨hi,hj⟩ := g.wf.2.1 (i, j) hij
      simp only [t, dite_eq_left hi, dite_eq_left hj]
      have := hs.2.2 ⟨i,hi⟩ ⟨j,hj⟩ hij
      have := hs.1 ⟨i,hi⟩
      omega
    · apply le_trans _ hc
      unfold total
      rw [← len, sum_fin_eq_sum_range]
      apply sum_le_sum
      intro i hi
      have h := mem_range.mp hi
      simp only [t, dite_eq_left h, date]
      have := hs.1 ⟨i,h⟩
      omega
  · rintro ⟨t, ht, ha, hc⟩
    refine ⟨fun i k => t i + k.val, ⟨fun i => by simp, ?_, ?_⟩, ?_⟩
    · intro k i j h
      have ne : t i ≠ t j := fun e => h (Fin.ext (ht
        (mem_range.mpr (len ▸ i.isLt)) (mem_range.mpr (len ▸ j.isLt)) e))
      dsimp only
      omega
    · intro i j h
      simpa [Nat.add_assoc] using ha i j h
    · apply le_trans _ hc
      unfold total
      rw [← len, sum_fin_eq_sum_range]
      apply sum_le_sum
      intro i hi
      simp only [dite_eq_left (mem_range.mp hi), date]
      change t i + 2 + 1 - (g.date i + 2) ≤ _
      omega

private theorem grid (b d : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (b * d), f i =
      ∑ v ∈ range b, ∑ j ∈ range d, f (v * d + j) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private theorem index {v j : ℕ} (hv : v < g.V) (hj : j < g.w) :
    v * g.w + j < g.V * g.w := by
  have h := Nat.mul_le_mul_right g.w hv
  rw [Nat.succ_mul] at h
  omega

private theorem coord (v : ℕ) {j : ℕ} (hj : j < g.w) :
    (v * g.w + j) / g.w = v ∧ (v * g.w + j) % g.w = j := by
  have hw : 0 < g.w := by omega
  constructor
  · rw [Nat.add_comm, Nat.mul_comm v, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hj,
      Nat.zero_add]
  · rw [Nat.mul_comm v, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

private def row (t : ℕ → ℕ) (v j : ℕ) := t (v * g.w + j)
private def rest (t : ℕ → ℕ) (j : ℕ) := t (g.V * g.w + j)

private theorem amounts (t : ℕ → ℕ) :
    (∑ i ∈ range g.N, g.price (t i)) =
      (∑ v ∈ range g.V, g.P (g.row t v)) + ∑ j ∈ range g.R, g.price (g.rest t j) ∧
    g.w * g.total t =
      (∑ v ∈ range g.V, g.w * g.C v (g.row t v)) +
        ∑ j ∈ range g.R, g.w * g.base (g.rest t j) := by
  constructor
  · unfold N
    rw [sum_range_add, grid]
    rfl
  · unfold total N
    rw [sum_range_add, grid, Nat.mul_add, mul_sum, Finset.mul_sum (s := range g.R)]
    congr 1
    · apply sum_congr rfl
      intro v hv
      unfold C
      congr 1
      apply sum_congr rfl
      intro j hj
      obtain ⟨a,b⟩ := g.coord v (mem_range.mp hj)
      simp only [date, ite_eq_left (g.index (mem_range.mp hv) (mem_range.mp hj)), a, b]
      rfl
    · apply sum_congr rfl
      intro j _
      simp [base, rest, date]

private theorem spacing {t : ℕ → ℕ} (ha : ∀ i j, (i, j) ∈ g.arcs → t i + 3 ≤ t j)
    {v : ℕ} (hv : v < g.V) {i j : ℕ} (hi : i ≤ j) (hj : j < g.w) :
    g.row t v i + 3 * (j - i) ≤ g.row t v j := by
  induction j, hi using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    have h' : g.row t v j + 3 ≤ g.row t v (j + 1) := by
      unfold row
      rw [← Nat.add_assoc]
      apply ha
      rw [g.arc, (g.coord v (by omega : j < g.w)).2]
      exact ⟨g.index hv (by omega), hj, rfl⟩
    specialize ih (by omega)
    omega

private def selected (t : ℕ → ℕ) := (range g.V).filter fun v => g.row t v 0 < g.D

-- The budget is the sum of slot prices divided by the width. Each chain costs at least
-- its share, so a feasible schedule must attain equality on every chain.
private theorem tight (hk : 3 ≤ g.k) {t : ℕ → ℕ} (ht : Set.InjOn t ↑(range g.N))
    (ha : ∀ i j, (i, j) ∈ g.arcs → t i + 3 ≤ t j) (hc : g.total t ≤ g.budget) :
    (∀ i < g.N, t i < g.N) ∧
    (∀ v ∈ g.selected t, ∀ j < g.w, g.due v j < g.D → g.row t v j < g.due v j) ∧
    (∀ v < g.V, v ∉ g.selected t → g.B ≤ g.row t v 0 + 1) := by
  have h (v : ℕ) (hv : v ∈ range g.V) :
      g.P (g.row t v) ≤ g.w * g.C v (g.row t v) ∧
      (g.D ≤ g.row t v 0 → g.P (g.row t v) = g.w * g.C v (g.row t v) →
        g.B ≤ g.row t v 0 + 1) := by
    rcases lt_or_ge (g.row t v 0) g.D with he | he
    · exact ⟨(g.early hk v _ he).1, fun hn => (he.not_ge hn).elim⟩
    have hl := g.late hk v _ he (fun j hj => by
      simpa using g.spacing ha (mem_range.mp hv) (Nat.zero_le j) hj)
    exact ⟨hl.1, fun _ => hl.2.1⟩
  have le := fun v hv => (h v hv).1
  have le' : ∑ j ∈ range g.R, g.price (g.rest t j) ≤
      ∑ j ∈ range g.R, g.w * g.base (g.rest t j) := sum_le_sum fun _ _ => Nat.sub_le ..
  obtain ⟨e,f⟩ := g.amounts t
  rw [g.budget_eq, Nat.le_div_iff_mul_le (by have := g.width; omega), mul_comm] at hc
  have hs := sum_le_sum le
  have im := g.slots ht (by omega)
  have same : ∑ i ∈ range g.N, g.price (t i) = ∑ i ∈ range g.N, g.price i := by
    rw [← sum_image ht, im]
  have eq := (sum_eq_sum_iff_of_le le).mp (by omega)
  refine ⟨fun i hi => mem_range.mp (im ▸ mem_image_of_mem t (mem_range.mpr hi)), ?_, ?_⟩
  · intro v hv
    obtain ⟨hv, he⟩ := mem_filter.mp hv
    exact (g.early hk v _ he).2 (eq v hv)
  · intro v hv he
    have hn : g.D ≤ g.row t v 0 := le_of_not_gt fun h' =>
      he (mem_filter.mpr ⟨mem_range.mpr hv, h'⟩)
    exact (h v (mem_range.mpr hv)).2 hn (eq v (mem_range.mpr hv))

private theorem injRow {t : ℕ → ℕ} (ht : Set.InjOn t ↑(range g.N))
    {s : Finset ℕ} (hs : s ⊆ range g.V) {d : ℕ} (hd : d ≤ g.w) :
    Set.InjOn (fun p : ℕ × ℕ => g.row t p.1 p.2) ↑(s ×ˢ range d) := by
  rintro ⟨u,i⟩ hu ⟨v,j⟩ hv he
  obtain ⟨hu,hi⟩ := mem_product.mp hu
  obtain ⟨hv,hj⟩ := mem_product.mp hv
  have hi' := (mem_range.mp hi).trans_le hd
  have hj' := (mem_range.mp hj).trans_le hd
  have h : u * g.w + i = v * g.w + j := ht
    (mem_range.mpr ((g.index (mem_range.mp (hs hu)) hi').trans_le (Nat.le_add_right ..)))
    (mem_range.mpr ((g.index (mem_range.mp (hs hv)) hj').trans_le (Nat.le_add_right ..))) he
  obtain ⟨a,b⟩ := g.coord u hi'
  rw [h, (g.coord v hj').1] at a
  rw [h, (g.coord v hj').2] at b
  exact Prod.ext a.symm b.symm

private theorem enough {t : ℕ → ℕ} (ht : Set.InjOn t ↑(range g.N))
    (hn : ∀ i < g.N, t i < g.N)
    (ha : ∀ i j, (i, j) ∈ g.arcs → t i + 3 ≤ t j)
    (hl : ∀ v < g.V, v ∉ g.selected t → g.B ≤ g.row t v 0 + 1) :
    g.k ≤ (g.selected t).card := by
  let s := range g.V \ g.selected t
  let f := fun p : ℕ × ℕ => g.row t p.1 p.2
  have sub : ((s ×ˢ range g.w).image f) ⊆ Ico (g.B - 1) g.N := by
    intro x hx
    obtain ⟨⟨v,j⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hv,hj⟩ := mem_product.mp hp
    dsimp only at hv hj
    obtain ⟨hv,hv'⟩ := mem_sdiff.mp hv
    have hv'' := mem_range.mp hv
    have hj' := mem_range.mp hj
    apply mem_Ico.mpr
    refine ⟨?_, hn _ ((g.index hv'' hj').trans_le (Nat.le_add_right ..))⟩
    have := g.spacing ha hv'' (Nat.zero_le j) hj'
    have := hl v hv'' hv'
    change _ ≤ g.row t v j
    omega
  have h := card_le_card sub
  rw [card_image_of_injOn (g.injRow ht (show s ⊆ range g.V from sdiff_subset) le_rfl),
    card_product, card_range, Nat.card_Ico, g.count] at h
  by_contra! hc
  have cs : s.card = g.V - (g.selected t).card := by
    unfold s
    rw [card_sdiff_of_subset (show g.selected t ⊆ range g.V from
      filter_subset ..), card_range]
  have hv : 3 * (g.n - g.k) + 1 ≤ s.card := by unfold V at cs; omega
  have := Nat.mul_le_mul_right g.w hv
  rw [Nat.add_mul, one_mul] at this
  have := g.width
  omega

private theorem hit_iff (v : ℕ) {r : ℕ} (hr : r < g.es.length) :
    g.hit v r = true ↔ v = g.es[r].1 ∨ v = g.es[r].2 := by
  rw [hit, List.drop_eq_getElem_cons hr]
  simp only [List.take_succ_cons, List.take_zero, List.any_cons, List.any_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq]

-- For an edge with two selected endpoints, the first d jobs on each selected chain and
-- one more at both endpoints would occupy k * d + 2 distinct slots before k * d + 1.
private theorem sound (hk : 3 ≤ g.k) (hf : F3UnitChainsTotalTardinessFeasible g.shop) :
    ∃ s : Finset ℕ, s ⊆ range g.n ∧ s.card = g.k ∧
      ∀ u ∈ s, ∀ v ∈ s, u < v → (u, v) ∉ g.es := by
  obtain ⟨t, ht, ha, hc⟩ := g.schedule.mp hf
  obtain ⟨hn, hd, hl⟩ := g.tight hk ht ha hc
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (g.enough ht hn ha hl)
  have hw := g.width
  have hv : s ⊆ range g.V := hs.trans (filter_subset ..)
  refine ⟨s, ?_, hcard, ?_⟩
  · intro v h
    apply mem_range.mpr
    by_contra h'
    have he : g.due v 1 = 0 := by simp [due, h']
    have hp : 0 < g.D := Nat.mul_pos (by omega) (by omega)
    have := hd v (hs h) 1 (by omega) (he ▸ hp)
    omega
  intro u hu v hv' huv hmem
  obtain ⟨r, hr, he⟩ := List.mem_iff_getElem.mp hmem
  let d := 4 + 2 * r
  have hdw : d + 1 ≤ g.w := by unfold d w; omega
  have hcut : g.cut r < g.D := by
    have := Nat.mul_le_mul_left g.k hdw
    rw [Nat.mul_succ] at this
    change g.k * d + 1 < g.k * g.w
    omega
  have bound (a : ℕ) (h : a ∈ s) :
      g.row t a (3 + 2 * r + (if g.hit a r then 1 else 0)) < g.cut r := by
    let b := if g.hit a r then 1 else 0
    have hb : b ≤ 1 := by unfold b; split <;> omega
    have eq : g.due a (3 + 2 * r + b) = g.cut r := by rw [g.edgeDue a r b hb hr, ite_eq_left rfl]
    exact (hd a (hs h) _ (by unfold d at hdw; omega) (eq.trans_lt hcut)).trans_eq eq
  let A := s ×ˢ range d
  let U := insert (u, d) (insert (v, d) A)
  have cu : U.card = g.k * d + 2 := by
    have hne : u ≠ v := huv.ne
    simp [U, A, hne, hcard]
  have sub : U ⊆ s ×ˢ range g.w := by
    simp only [U, insert_subset_iff, mem_product, mem_range]
    exact ⟨⟨hu, hdw⟩, ⟨hv', hdw⟩, product_subset_product (Subset.refl _) (range_mono (by omega))⟩
  have hh (a : ℕ) (h : a ∈ s) (h' : a = u ∨ a = v) : g.row t a d < g.cut r := by
    have hh' := (g.hit_iff a hr).mpr (by rw [he]; exact h')
    simpa only [hh', ite_true, show 3 + 2 * r + 1 = d by unfold d; omega] using bound a h
  have lim := card_le_card_of_injOn (fun p : ℕ × ℕ => g.row t p.1 p.2)
    (s := U) (t := range (g.cut r)) (by
      intro p hp
      apply mem_range.mpr
      rcases mem_insert.mp hp with rfl | hp
      · exact hh u hu (.inl rfl)
      rcases mem_insert.mp hp with rfl | hp
      · exact hh v hv' (.inr rfl)
      obtain ⟨ha', hj⟩ := mem_product.mp hp
      have hj' := mem_range.mp hj
      have hb := bound p.1 ha'
      have h₁ : (if g.hit p.1 r then 1 else 0 : ℕ) ≤ 1 := by split <;> omega
      unfold d at hj'
      have h₂ := g.spacing ha (mem_range.mp (hv ha')) (i := p.2)
        (j := 3 + 2 * r + (if g.hit p.1 r then 1 else 0)) (by omega)
        (by unfold d at hdw; omega)
      dsimp only
      omega) ((g.injRow ht hv le_rfl).mono sub)
  rw [cu, card_range] at lim
  change g.k * d + 2 ≤ g.k * d + 1 at lim
  omega

-- An injective numbering suffices, since all the time slots are then filled.
private theorem numbering (s : Finset ℕ) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑s ∧ ∀ v ∈ s, f v < s.card := by
  let e := equivFinOfCardEq (s := s) rfl
  refine ⟨fun v => if h : v ∈ s then (e ⟨v, h⟩).val else 0, ?_, ?_⟩
  · intro u hu v hv he
    simp only [dite_eq_left (show u ∈ s from hu), dite_eq_left (show v ∈ s from hv)] at he
    exact congrArg Subtype.val (e.injective (Fin.ext he))
  · intro v hv
    dsimp only
    rw [dite_eq_left hv]
    exact Fin.isLt _

private theorem assemble (T : ℕ → ℕ → ℕ)
    (hi : Set.InjOn (fun p : ℕ × ℕ => T p.1 p.2) ↑(range g.V ×ˢ range g.w))
    (hb : ∀ v < g.V, ∀ j < g.w, T v j < g.D ∨ (g.B ≤ T v j ∧ T v j < g.N))
    (hs : ∀ v < g.V, ∀ j, j + 1 < g.w → T v j + 3 ≤ T v (j + 1))
    (he : ∀ v < g.V, g.P (T v) = g.w * g.C v (T v)) :
    F3UnitChainsTotalTardinessFeasible g.shop := by
  let m := g.V * g.w
  let t i := if i < m then T (i / g.w) (i % g.w) else g.D + (i - m)
  have hw : 0 < g.w := by have := g.width; omega
  have hpair (i : ℕ) (h : i < m) : (i / g.w, i % g.w) ∈ range g.V ×ˢ range g.w :=
    mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr h),
      mem_range.mpr (Nat.mod_lt _ hw)⟩
  have h₁ (i : ℕ) (h : i < m) : t i < g.D ∨ (g.B ≤ t i ∧ t i < g.N) := by
    rw [show t i = T (i / g.w) (i % g.w) from ite_eq_left h]
    exact hb _ ((Nat.div_lt_iff_lt_mul hw).mpr h) _ (Nat.mod_lt _ hw)
  have h₂ (i : ℕ) (h : ¬i < m) (hn : i < g.N) : t i = g.D + (i - m) ∧ t i < g.B := by
    change i < m + g.R at hn
    simp only [t, ite_eq_right h, B, true_and]
    omega
  have hbn : g.B ≤ g.N := by rw [g.count]; omega
  have hdb : g.D ≤ g.B := Nat.le_add_right ..
  have inj : Set.InjOn t ↑(range g.N) := by
    intro i hi' j hj' eq
    have hin := mem_range.mp hi'
    have hjn := mem_range.mp hj'
    by_cases a : i < m
    · by_cases b : j < m
      · simp only [t, ite_eq_left a, ite_eq_left b] at eq
        have e := hi (hpair i a) (hpair j b) eq
        have z := congrArg (fun p : ℕ × ℕ => g.w * p.1 + p.2) e
        simpa only [Nat.div_add_mod] using z
      have := h₁ i a
      have := h₂ j b hjn
      omega
    have := h₂ i a hin
    by_cases b : j < m
    · have := h₁ j b; omega
    have := h₂ j b hjn
    omega
  have im : (range g.N).image t = range g.N := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn inj).ge
    intro x hx
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    by_cases a : i < m
    · have := h₁ i a; omega
    exact (h₂ i a (mem_range.mp hi')).2.trans_le hbn
  have row_eq (v : ℕ) (hv : v < g.V) (j : ℕ) (hj : j < g.w) :
      g.row t v j = T v j := by
    have h : v * g.w + j < m := g.index hv hj
    simp only [row, t, ite_eq_left h, (g.coord v hj).1, (g.coord v hj).2]
  apply g.schedule.mpr
  refine ⟨t, inj, ?_, ?_⟩
  · intro i j h
    obtain ⟨hi₀, hj, rfl⟩ := (g.arc ..).mp h
    have hv := (Nat.div_lt_iff_lt_mul hw).mpr hi₀
    have hh := hs _ hv _ hj
    rw [← row_eq _ hv _ hj, ← row_eq _ hv (i % g.w) (by omega)] at hh
    unfold row at hh
    rwa [← Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod] at hh
  rw [g.budget_eq, Nat.le_div_iff_mul_le hw, mul_comm, ← im, sum_image inj]
  obtain ⟨e, f⟩ := g.amounts t
  rw [e, f]
  apply le_of_eq
  congr 1
  · apply sum_congr rfl
    intro v hv
    have eq := row_eq v (mem_range.mp hv)
    have ep : g.P (g.row t v) = g.P (T v) :=
      sum_congr rfl fun j hj => congrArg g.price (eq j (mem_range.mp hj))
    have ec : g.C v (g.row t v) = g.C v (T v) :=
      sum_congr rfl fun j hj => congrArg (g.cost v j) (eq j (mem_range.mp hj))
    rw [ep, ec, he v (mem_range.mp hv)]
  · apply sum_congr rfl
    intro j hj
    have ht : g.rest t j = g.D + j := by
      simp [rest, t, m]
    have hz : g.rebate (g.rest t j) = 0 := by
      have := mem_range.mp hj
      unfold rebate B
      omega
    simpa only [hz, Nat.add_zero] using (g.balance (g.rest t j)).symm

private def tailSlot (r j : ℕ) := g.B + (r / 3) * (3 * g.w) + 3 * j + r % 3

private theorem block_lt {a b d j : ℕ} (ha : a < b) (hj : j < d) :
    a * d + j < b * d := by
  have h := Nat.mul_le_mul_right d ha
  rw [Nat.succ_mul] at h
  omega

private theorem tailBound {r j : ℕ} (hr : r < 3 * (g.n - g.k)) (hj : j < g.w) :
    g.B ≤ g.tailSlot r j ∧ g.tailSlot r j < g.N := by
  have h := block_lt (show r / 3 < g.n - g.k by omega) (show 3 * j + r % 3 < 3 * g.w by omega)
  rw [show (g.n - g.k) * (3 * g.w) = 3 * (g.n - g.k) * g.w by ring] at h
  unfold tailSlot
  rw [g.count]
  omega

private theorem tailInj {r s i j : ℕ} (hi : i < g.w) (hj : j < g.w)
    (e : g.tailSlot r i = g.tailSlot s j) : r = s ∧ i = j := by
  unfold tailSlot at e
  have h : r / 3 = s / 3 := by
    rcases lt_trichotomy (r / 3) (s / 3) with h | h | h
    · have := block_lt h (show 3 * i + r % 3 < 3 * g.w by omega); omega
    · exact h
    · have := block_lt h (show 3 * j + s % 3 < 3 * g.w by omega); omega
  rw [h] at e
  omega

private theorem frontDue {v : ℕ} (hv : v < g.n)
    (f : ℕ → ℕ) (hf : ∀ j, f j < g.k)
    (hz : ∀ r < g.es.length, g.hit v r → f (4 + 2 * r) = 0)
    (j : ℕ) (hj : j < g.w) : j * g.k + f j < g.due v j := by
  have hl := block_lt hj (hf j)
  rw [Nat.mul_comm g.w] at hl
  change j * g.k + f j < g.D at hl
  have hn : g.D ≤ g.N := by rw [g.count]; unfold B; omega
  have h := hf j
  unfold due
  split
  · omega
  split
  · subst j
    rw [one_mul]
    omega
  split
  · subst j
    omega
  dsimp only
  split
  · rename_i hr
    split
    · rename_i e
      split
      · rename_i he
        have eq : j = 4 + 2 * ((j - 3) / 2) := by omega
        have hzero := hz _ hr e
        rw [← eq] at hzero
        unfold cut
        rw [← eq, hzero, Nat.mul_comm]
        omega
      exact hl
    split
    · have hb := block_lt (show j < 4 + 2 * ((j - 3) / 2) by omega) h
      unfold cut
      rw [Nat.mul_comm g.k]
      omega
    exact hl
  exact hl

private theorem complete (hk : 3 ≤ g.k) {s : Finset ℕ} (hn : s ⊆ range g.n)
    (hc : s.card = g.k) (f : ℕ → ℕ → ℕ) (hi : ∀ j, Set.InjOn (f j) ↑s)
    (hf : ∀ j, ∀ v ∈ s, f j v < g.k)
    (hs : ∀ j, ∀ v ∈ s, f j v + 3 ≤ g.k + f (j + 1) v)
    (hz : ∀ v ∈ s, ∀ r < g.es.length, g.hit v r → f (4 + 2 * r) v = 0) :
    F3UnitChainsTotalTardinessFeasible g.shop := by
  have hkn := card_le_card hn
  rw [hc, card_range] at hkn
  let l := range g.V \ s
  have cl : l.card = 3 * (g.n - g.k) := by
    have h : s ⊆ range g.V := hn.trans (range_mono (by unfold V; omega))
    rw [show l = range g.V \ s from rfl, card_sdiff_of_subset h, card_range, hc]
    unfold V
    omega
  obtain ⟨r, ir, br⟩ := numbering l
  rw [cl] at br
  let T v j := if v ∈ s then j * g.k + f j v else g.tailSlot (r v) j
  have a (v) (h : v ∈ s) (j) (hj : j < g.w) : T v j < g.D := by
    simp only [T, ite_eq_left h, D]
    rw [Nat.mul_comm g.k]
    exact block_lt hj (hf j v h)
  have b (v) (h : v < g.V) (h' : v ∉ s) (j) (hj : j < g.w) :
      g.B ≤ T v j ∧ T v j < g.N := by
    simp only [T, ite_eq_right h']
    exact g.tailBound (br v (mem_sdiff.mpr ⟨mem_range.mpr h, h'⟩)) hj
  have hdb : g.D ≤ g.B := Nat.le_add_right ..
  apply g.assemble T
  · rintro ⟨u, i⟩ hu ⟨v, j⟩ hv e
    simp only [mem_coe, mem_product, mem_range] at hu hv
    change T u i = T v j at e
    by_cases x : u ∈ s
    · by_cases y : v ∈ s
      · simp only [T, ite_eq_left x, ite_eq_left y] at e
        rcases lt_trichotomy i j with h | rfl | h
        · have := block_lt h (hf i u x); omega
        · exact Prod.ext (hi i x y (Nat.add_left_cancel e)) rfl
        · have := block_lt h (hf j v y); omega
      have := a u x i hu.2
      have := b v hv.1 y j hv.2
      omega
    by_cases y : v ∈ s
    · have := a v y j hv.2
      have := b u hu.1 x i hu.2
      omega
    simp only [T, ite_eq_right x, ite_eq_right y] at e
    obtain ⟨hr, hj⟩ := g.tailInj hu.2 hv.2 e
    exact Prod.ext (ir (mem_sdiff.mpr ⟨mem_range.mpr hu.1, x⟩)
      (mem_sdiff.mpr ⟨mem_range.mpr hv.1, y⟩) hr) hj
  · intro v hv j hj
    by_cases h : v ∈ s
    · exact .inl (a v h j hj)
    exact .inr (b v hv h j hj)
  · intro v _ j _
    by_cases h : v ∈ s
    · simp only [T, ite_eq_left h, Nat.succ_mul]
      have := hs j v h
      omega
    simp only [T, ite_eq_right h, tailSlot]
    omega
  intro v hv
  by_cases h : v ∈ s
  · unfold P C
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have h₁ := a v h j hj'
    have h₂ : T v j < g.due v j := by
      simp only [T, ite_eq_left h]
      exact g.frontDue (mem_range.mp (hn h)) (fun i => f i v) (fun i => hf i v h) (hz v h) j hj'
    simp [price, base, cost, Nat.sub_eq_zero_of_le h₁, Nat.sub_eq_zero_of_le h₂]
  have h₀ := b v hv h 0 (by have := g.width; omega)
  have lag (j : ℕ) : T v 0 + 3 * j = T v j := by
    simp only [T, ite_eq_right h, tailSlot]
    omega
  exact (g.late hk v (T v) (hdb.trans h₀.1) (fun j _ => (lag j).le)).2.2
    h₀.2 h₀.1 (fun j _ => lag j)

end Data

open Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

private def graphData (n k : ℕ) (es : List (ℕ × ℕ)) : Data := ⟨n + 3, k + 3, es⟩

private theorem fromShop (n k : ℕ) (bits : List Bool) (hb : bits.length = (pairs n).length)
    (hf : F3UnitChainsTotalTardinessFeasible (graphData n k (edgesOfBits n bits)).shop) :
    ∃ s, (toGraph n bits).IsNIndepSet k s := by
  obtain ⟨s, hs, hc, h⟩ := Data.sound _ (by simp [graphData]) hf
  change s ⊆ range (n + 3) at hs
  change s.card = k + 3 at hc
  let a := s ∩ range n
  have hle : k ≤ a.card := by
    have hu : s ⊆ a ∪ Ico n (n + 3) := by
      intro i hi
      have := mem_range.mp (hs hi)
      simp [a, hi]
      omega
    have := (card_le_card hu).trans (card_union_le ..)
    rw [Nat.card_Ico] at this
    omega
  obtain ⟨b, sub, card⟩ := exists_subset_card_eq hle
  let z := univ.filter fun i : Fin n => i.val ∈ b
  have image : z.image Fin.val = b := by
    ext i
    constructor
    · intro hi
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hv).2
    intro hi
    have hn := mem_range.mp (mem_inter.mp (sub hi)).2
    exact mem_image.mpr ⟨⟨i, hn⟩, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
  have hz (i : Fin n) (hi : i ∈ z) : i.val ∈ s :=
    (mem_inter.mp (sub (mem_filter.mp hi).2)).1
  refine ⟨z, (SimpleGraph.isNIndepSet_iff ..).mpr ⟨?_, ?_⟩⟩
  · intro i hi j hj ne adj
    have he : adjBits n bits i j = true := adj.2
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from ne ∘ Fin.ext) with e | e
    · exact h _ (hz i hi) _ (hz j hj) e ((mem_edges hb e j.isLt).mpr he)
    rw [adjBits_comm] at he
    exact h _ (hz j hj) _ (hz i hi) e ((mem_edges hb e i.isLt).mpr he)
  rw [← card_image_of_injective z Fin.val_injective, image, card]

-- Number the chosen vertices afresh for each layer, with at most one prescribed first job.
private theorem priority {s : Finset ℕ} (p : ℕ → Prop)
    (hu : ∀ u ∈ s, ∀ v ∈ s, p u → p v → u = v) :
    ∃ f : ℕ → ℕ, Set.InjOn f ↑s ∧ (∀ v ∈ s, f v < s.card) ∧
      ∀ v ∈ s, p v → f v = 0 := by
  by_cases h : ∃ v ∈ s, p v
  · obtain ⟨v, hv, hp⟩ := h
    obtain ⟨f, hi, hf⟩ := Data.numbering (s.erase v)
    refine ⟨fun u => if u = v then 0 else f u + 1, ?_, ?_, ?_⟩
    · intro a ha b hb he
      dsimp only at he
      by_cases h₁ : a = v
      · subst a
        by_cases h₂ : b = v
        · exact h₂.symm
        simp [h₂] at he
      by_cases h₂ : b = v
      · subst b; simp [h₁] at he
      simp only [ite_eq_right h₁, ite_eq_right h₂] at he
      exact hi (mem_erase.mpr ⟨h₁, ha⟩) (mem_erase.mpr ⟨h₂, hb⟩) (Nat.succ.inj he)
    · intro a ha
      have := card_pos.mpr (show s.Nonempty from ⟨v, hv⟩)
      dsimp only
      split
      · omega
      rename_i h'
      have := hf a (mem_erase.mpr ⟨h', ha⟩)
      rw [card_erase_of_mem hv] at this
      omega
    intro a ha h'
    simp [hu a ha v hv h' hp]
  obtain ⟨f, hi, hf⟩ := Data.numbering s
  exact ⟨f, hi, hf, fun v hv hp => (h ⟨v, hv, hp⟩).elim⟩

-- Three isolated vertices occupy the final three positions in each early layer.
-- The original vertices can then change order freely between consecutive layers.
private theorem toShop (n k : ℕ) (bits : List Bool) (hb : bits.length = (pairs n).length)
    (hi : ∃ s, (toGraph n bits).IsNIndepSet k s) :
    F3UnitChainsTotalTardinessFeasible (graphData n k (edgesOfBits n bits)).shop := by
  obtain ⟨s, hs⟩ := hi
  let g := graphData n k (edgesOfBits n bits)
  let a := s.image Fin.val
  have ca : a.card = k := (card_image_of_injective _ Fin.val_injective).trans hs.card_eq
  have ha (i) (h : i ∈ a) : i < n := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp h
    exact v.isLt
  have avoid (r : ℕ) (hr : r < g.es.length) : g.es[r].1 ∈ a → g.es[r].2 ∉ a := by
    intro h₁ h₂
    obtain ⟨u, hu, eq₁⟩ := mem_image.mp h₁
    obtain ⟨v, hv, eq₂⟩ := mem_image.mp h₂
    have he : (u.val, v.val) ∈ edgesOfBits n bits := by
      rw [eq₁, eq₂, Prod.mk.eta]
      exact List.getElem_mem ..
    have hlt : u.val < v.val := (edge_increasing he).1
    have ne : u ≠ v := fun h => hlt.ne (congrArg Fin.val h)
    exact hs.isIndepSet hu hv ne ⟨ne, (mem_edges hb hlt v.isLt).mp he⟩
  let p (j v : ℕ) := ∃ r < g.es.length, j = 4 + 2 * r ∧ g.hit v r
  have unique (j) : ∀ u ∈ a, ∀ v ∈ a, p j u → p j v → u = v := by
    rintro u hu v hv ⟨r, hr, hj, h₁⟩ ⟨r', _, hj', h₂⟩
    obtain rfl : r' = r := by omega
    rw [g.hit_iff _ hr] at h₁ h₂
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
    · rfl
    · exact (avoid _ hr hu hv).elim
    · exact (avoid _ hr hv hu).elim
    · rfl
  choose f inj bound zero using fun j => priority (p j) (unique j)
  rw [ca] at bound
  let A := a ∪ Ico n (n + 3)
  have mem (v : ℕ) (hv : v ∈ A) : v ∈ a ∨ n ≤ v ∧ v < n + 3 :=
    (mem_union.mp hv).imp_right mem_Ico.mp
  have dis : Disjoint a (Ico n (n + 3)) :=
    disjoint_left.mpr fun i hi h => (ha i hi).not_ge (mem_Ico.mp h).1
  have cA : A.card = g.k := by
    rw [show A = a ∪ Ico n (n + 3) from rfl, card_union_of_disjoint dis, ca, Nat.card_Ico]
    change k + _ = k + 3
    omega
  let F j v := if v < n then f j v else k + (v - n)
  have real (v) (hv : v ∈ A) (h : v < n) : v ∈ a :=
    (mem v hv).resolve_right (fun h' => h.not_ge h'.1)
  refine g.complete (by simp [g, graphData]) (s := A) ?sub cA F ?_ ?_ ?_ ?_
  case sub =>
    intro v hv
    apply mem_range.mpr
    change v < n + 3
    rcases mem v hv with h | h
    · have := ha v h; omega
    exact h.2
  · intro j u hu v hv e
    dsimp only [F] at e
    split_ifs at e with h₁ h₂ h₃
    · exact inj j (real u hu h₁) (real v hv h₂) e
    · have := bound j u (real u hu h₁); omega
    · have := bound j v (real v hv h₃); omega
    omega
  · intro j v hv
    change F j v < k + 3
    unfold F
    split
    · rename_i h
      have := bound j v (real v hv h)
      omega
    rcases mem v hv with h | h
    · have := ha v h; omega
    omega
  · intro j v hv
    change F j v + 3 ≤ k + 3 + F (j + 1) v
    unfold F
    split
    · rename_i h
      have := bound j v (real v hv h)
      omega
    omega
  · intro v hv r hr h
    have he : g.es[r] ∈ edgesOfBits n bits := List.getElem_mem ..
    have e := edge_increasing he
    have h' := (g.hit_iff v hr).mp h
    have lt : v < n := by omega
    rw [show F (4 + 2 * r) v = f (4 + 2 * r) v from ite_eq_left lt]
    exact zero _ v (real v hv lt) ⟨r, hr, rfl, h⟩

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

private abbrev Input := ℕ × List (ℕ × ℕ) × ℕ × ℕ

-- Reuse the Karp graph parser and edge emitter. A failed parse requests one vertex from none.
private def readGraph (x : List Bool) : Input :=
  (bitDecode (α := Input) (cliqueToDensest x)).elim (0, [], 1, 0) id

private def dataOf (x : List Bool) : Data :=
  graphData (readGraph x).1 (readGraph x).2.2.1 (readGraph x).2.1

private theorem readPoly : PolyRaw readGraph := by
  apply PolyRaw.of_bits
  refine isPolyTime_cliqueToDensest.comp (PolyRaw.decodeElim ?_ ?_ PolyRaw.id (0, [], 1, 0))
  · exact polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  exact polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))

private theorem parsed (x : List Bool) :
    (indSetDec x = false ∧ readGraph x = (0, [], 1, 0)) ∨
    ∃ k n bits, x = encodeKG k n bits ∧ bits.length = (pairs n).length ∧
      readGraph x = (n, edgesOfBits n bits, k, k.choose 2) := by
  have bad : bitDecode (α := Input) [] = none := rfl
  unfold readGraph cliqueToDensest
  cases h : decodeKG x with
  | none => exact .inl ⟨kgDec_of_decodeKG_eq_none h, rfl⟩
  | some z =>
    obtain ⟨k, n, bits⟩ := z
    have he := decodeKG_eq_some_iff.mp h
    by_cases hb : bits.length = (pairs n).length
    · refine .inr ⟨k, n, bits, he, hb, ?_⟩
      simp [hb, bitDecode_bitEncode]
    left
    refine ⟨?_, by simp [hb, bad]⟩
    rw [he, Bool.eq_false_iff, indSetDec, ne_eq, kgDec_encodeKG_eq_true]
    simp [hb]

private theorem correct (x : List Bool) :
    indSetDec x = f3UnitChainsTotalTardinessDec (bitEncode (dataOf x).shop) := by
  rw [Bool.eq_iff_iff]
  simp only [f3UnitChainsTotalTardinessDec, bitDecode_bitEncode, decide_eq_true_eq,
    Data.wf, true_and]
  unfold dataOf
  rcases parsed x with ⟨h, e⟩ | ⟨k, n, bits, he, hb, e⟩
  · rw [h, e]
    constructor
    · simp
    intro hf
    obtain ⟨s, hs, hc, _⟩ := Data.sound _ (by decide) hf
    have hle := card_le_card hs
    rw [card_range, hc] at hle
    exact (show ¬4 ≤ (3 : ℕ) by decide) hle |>.elim
  rw [e, he, indSetDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  exact ⟨toShop n k bits hb, fromShop n k bits hb⟩

private theorem jobBound (x : List Bool) :
    (dataOf x).N ≤ 200 * ((bitEncode x).length + 1) ^ 3 := by
  let g := dataOf x
  let L := (bitEncode x).length + 1
  have hlen := PolyRaw.length_le_encode_list x
  have h : g.k ≤ L + 3 ∧ g.n ≤ L + 3 ∧ g.es.length ≤ L := by
    unfold g dataOf graphData L
    rcases parsed x with ⟨_, e⟩ | ⟨k, n, bits, he, hb, e⟩
    · rw [e]; dsimp; omega
    have hl : x.length = k + n + bits.length + 2 := by
      rw [he]
      simp [encodeKG]
      omega
    have := (edges_sublist n bits).length_le
    rw [e]
    dsimp only
    omega
  have hv : g.V ≤ 4 * (L + 3) := by unfold Data.V; omega
  have hk := h.1
  have hm := h.2.2
  change g.N ≤ 200 * L ^ 3
  calc
    g.N ≤ 4 * (L + 3) * (2 * L + 5) +
        ((L + 3) * (L * L + 6 * L + 5) + 2 * L + 6) := by
      unfold Data.N Data.w Data.R
      gcongr
    _ ≤ 200 * L ^ 3 := by
      unfold L
      nlinarith [Nat.zero_le (bitEncode x).length]

section Polynomial

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyFilter {l : α → List β} {p : α → β → Bool}
    (hl : PolyRaw l) (hp : PolyRaw (fun z : α × β => p z.1 z.2)) :
    PolyRaw (fun x => (l x).filter (p x)) := by
  refine (PolyRaw.listFlatMap (f := fun x y => if p x y then [y] else []) hl
    (hp.ite (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons a t ih => cases e : p x a <;> simp [List.filter, e, ih]

private theorem polyHit {l : α → List (ℕ × ℕ)} {v r : α → ℕ}
    (hl : PolyRaw l) (hv : PolyRaw v) (hr : PolyRaw r) :
    PolyRaw (fun x => (((l x).drop (r x)).take 1).any fun e =>
      v x == e.1 || v x == e.2) := by
  have ht := (hl.pair hr).comp PolyRaw.dropTakeOne
  have he : PolyRaw (fun z : α × ℕ × ℕ => v z.1 == z.2.1 || v z.1 == z.2.2) := by
    have h := PolyRaw.fst (β := ℕ × ℕ) |>.comp hv
    exact (PolyRaw.boolOp (· || ·) ((h.pair PolyRaw.snd_fst).comp PolyRaw.natEq)
      ((h.pair PolyRaw.snd_snd).comp PolyRaw.natEq)).congr fun z => by rw [Bool.eq_iff_iff]; simp
  have hf := polyFilter (p := fun x e => v x == e.1 || v x == e.2) ht he
  refine (((PolyRaw.const 0).pair (hf.comp PolyRaw.length)).comp PolyRaw.natLt).congr fun x => ?_
  rw [Bool.eq_iff_iff]
  simp [List.length_pos_iff_exists_mem]

private theorem branchLt {a b : α → ℕ} {u v : α → β} (ha : PolyRaw a) (hb : PolyRaw b)
    (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun x => if a x < b x then u x else v x) :=
  (((ha.pair hb).comp PolyRaw.natLt).ite hu hv).congr fun x => by simp

private theorem branchEq {a b : α → ℕ} {u v : α → β} (ha : PolyRaw a) (hb : PolyRaw b)
    (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun x => if a x = b x then u x else v x) :=
  (((ha.pair hb).comp PolyRaw.natEq).ite hu hv).congr fun x => by simp

end Polynomial

open PolyRaw (const)

private theorem polyNVertices : PolyRaw (fun x => (dataOf x).n) :=
  (readPoly.comp PolyRaw.fst).natAdd (const 3)

private theorem polyK : PolyRaw (fun x => (dataOf x).k) :=
  (readPoly.comp (PolyRaw.snd_snd.comp PolyRaw.fst)).natAdd (const 3)

private theorem polyEdges : PolyRaw (fun x => (dataOf x).es) :=
  readPoly.comp PolyRaw.snd_fst

private theorem polyW : PolyRaw (fun x => (dataOf x).w) :=
  ((const 2).natMul (polyEdges.comp PolyRaw.length)).natAdd (const 5)

private theorem polyD : PolyRaw (fun x => (dataOf x).D) := polyK.natMul polyW

private theorem polyR : PolyRaw (fun x => (dataOf x).R) := by
  have m := polyEdges.comp PolyRaw.length
  have h := ((m.natMul m).natAdd ((const 6).natMul m)).natAdd (const 5)
  exact ((polyK.natMul h).natAdd ((const 2).natMul m)).natAdd (const 6)

private theorem polyM : PolyRaw (fun x => (dataOf x).V * (dataOf x).w) :=
  (polyK.natAdd ((const 3).natMul (polyNVertices.natSub polyK))).natMul polyW

private theorem polyN : PolyRaw (fun x => (dataOf x).N) := polyM.natAdd polyR

private theorem polyBudget : PolyRaw (fun x => (dataOf x).budget) := by
  have a := polyN.natSub polyD
  have b := polyN.natSub (polyD.natAdd polyR)
  have c := (a.natMul (a.natAdd (const 1))).natDiv (const 2)
  have d := (b.natMul (b.natAdd (const 1))).natDiv (const 2)
  exact ((polyW.natMul c).natSub d).natDiv polyW

private abbrev Position := List Bool × ℕ

private theorem polyIndex :
    PolyRaw (fun z : Position => z.2 % (dataOf z.1).w) :=
  (PolyRaw.snd.pair (PolyRaw.fst.comp polyW)).comp BinaryNatArith.natMod_raw

private theorem polyDate : PolyRaw (fun z : Position => (dataOf z.1).date z.2 + 2) := by
  have i : PolyRaw (fun z : Position => z.2) := PolyRaw.snd
  have x : PolyRaw (fun z : Position => z.1) := PolyRaw.fst
  have v := i.natDiv (x.comp polyW)
  have k := x.comp polyK
  have n := x.comp polyNVertices
  have d := x.comp polyD
  have r := (polyIndex.natSub (const 3)).natDiv (const 2)
  have twice := (const 2).natMul r
  have hit := polyHit (x.comp polyEdges) v r
  have pos := ((const 3).natAdd twice).natAdd (hit.ite (const 1) (const 0))
  have cut := (k.natMul ((const 4).natAdd twice)).natAdd (const 1)
  have edge := branchLt r ((x.comp polyEdges).comp PolyRaw.length)
    (branchEq polyIndex pos cut d) d
  have j₂ := branchEq polyIndex (const 2)
    (branchLt v n ((const 3).natMul k) ((const 5).natMul k)) edge
  have j₁ := branchEq polyIndex (const 1)
    (branchLt v n ((const 2).natMul k) (const 0)) j₂
  have due := branchEq polyIndex (const 0) (x.comp polyN) j₁
  exact (branchLt i (x.comp polyM) due d).natAdd (const 2)

private theorem polyShop : PolyRaw (fun x => (dataOf x).shop) := by
  let q : Polynomial ℕ := 200 * (Polynomial.X + 1) ^ 3
  have hq (x : List Bool) : (dataOf x).N ≤ q.eval (bitEncode x).length := by
    simpa [q] using jobBound x
  have dates := PolyRaw.listMap (f := fun x i => (dataOf x).date i + 2)
    (polyN.range q hq) polyDate
  have ids := polyM.range q (fun x => (Nat.le_add_right _ (dataOf x).R).trans (hq x))
  have link : PolyRaw (fun z : Position => (dataOf z.1).link z.2) :=
    ((polyIndex.natAdd (const 1)).pair (PolyRaw.fst.comp polyW)).comp PolyRaw.natLt
  have links := polyFilter (p := fun x => (dataOf x).link) ids link
  have i : PolyRaw (fun z : Position => z.2) := PolyRaw.snd
  have arcs := PolyRaw.listMap (f := fun _ i => (i, i + 1)) links (i.pair (i.natAdd (const 1)))
  exact dates.pair (arcs.pair polyBudget)

/-- **SAT reduces to FLOW SHOP `F3|p_ij=1;chains|ΣT_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: per the Brucker–Knust classification (*Complexity results for
scheduling problems*, class "Flow-shop problems without preemption", minimal NP-hard),
$F3|p_{ij} = 1; \mathrm{chains}|\sum T_i$ is NP-hard in the strong sense (citing Brucker and Knust
(1999)). -/
public theorem satDec_polyManyOneRed_f3UnitChainsTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec f3UnitChainsTotalTardinessDec
    := by
  refine (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans ?_
  exact ⟨fun x => bitEncode (dataOf x).shop,
    polyShop.isPolyTime.comp KeyTheorems.PHCollapse.polyEncode, correct⟩

end MetaMathlibExt.Complexity.NPComplete.F3UnitChainsTotalTardiness
