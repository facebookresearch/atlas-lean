/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletionDefs
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.PolyComponents
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to FLOW SHOP `F2|p_ij=1;chains|∑ w_i C_i`

This module proves `satDec_polyManyOneRed_unitFlowShopChainsWeightedCompletion`: SAT has a
polynomial-time many-one reduction to the two-machine unit flow shop with chains and weighted
completion time.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion

open UnitFlowShopTransportationDelays (IsUnitFlowShopSchedule)
open TwoProcessorUnitFlowShopChainsTardiness
  (TwoProcessorUnitFlowShopChainsTardinessInstance Job Arc WellFormed)
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

private abbrev Instance := TwoProcessorUnitFlowShopChainsTardinessInstance

/-- The same instance read on one machine: unit jobs, and a job starts at least one time unit
after its immediate predecessor completes. The bound is lowered by the total weight. -/
private def LagFeasible (i : Instance) : Prop :=
  ∃ S : Job i → ℕ, IsOneProcessorSchedule (fun _ => 1) S ∧
    (∀ a b, Arc i a b → S a + 2 ≤ S b) ∧
    ∑ j, weight i j * (S j + 1) + ∑ j, weight i j ≤ i.2.2

private theorem oneProcessor_unit {n : ℕ} {S : Fin n → ℕ} (h : Function.Injective S) :
    IsOneProcessorSchedule (fun _ => 1) S :=
  ⟨h, fun _ _ hlt => hlt⟩

private theorem sum_shift (i : Instance) (S : Job i → ℕ) :
    ∑ j, weight i j * (S j + 1) + ∑ j, weight i j = ∑ j, weight i j * (S j + 1 + 1) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.mul_succ (weight i j) (S j + 1)]

/-- Moving every first operation to just before its second operation keeps a flow-shop
schedule feasible, so the flow shop is the one-machine problem with unit lags. -/
private theorem feasible_iff_lag (i : Instance) :
    UnitFlowShopChainsWeightedCompletionFeasible i ↔ LagFeasible i := by
  constructor
  · rintro ⟨σ, ⟨hm, hflow⟩, harc, hk⟩
    have pos (j : Job i) : 1 ≤ σ 1 j := by have := hflow j; omega
    refine ⟨fun j => σ 1 j - 1, oneProcessor_unit fun a b h => (hm 1).1 ?_, ?_, ?_⟩
    · have := pos a; have := pos b; omega
    · intro a b e
      have := harc a b e; have := hflow b; have := pos a
      simp only; omega
    · rw [sum_shift]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) hk
      have := pos j
      congr 1; omega
  · rintro ⟨S, hS, harc, hk⟩
    refine ⟨fun m j => if m = 0 then S j else S j + 1, ⟨fun m => ?_, fun j => ?_⟩,
      fun a b e => ?_, ?_⟩
    · refine oneProcessor_unit fun a b h => hS.1 ?_
      by_cases hm : m = 0 <;> simp only [hm, ↓reduceIte] at h <;> omega
    · simp
    · have := harc a b e; simp; omega
    · rw [sum_shift] at hk
      simpa using hk

open Classical in
/-- The one-machine problem with unit lags as a decision problem over bitstrings, on the
instances of the flow shop. -/
private noncomputable def lagDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := Instance) x with
  | some i => decide (WellFormed i ∧ LagFeasible i)
  | none => false

private theorem dec_eq_lagDec : unitFlowShopChainsWeightedCompletionDec = lagDec := by
  funext x
  unfold unitFlowShopChainsWeightedCompletionDec lagDec
  cases MetaMathlibExt.BitstringEncoding.bitDecode (α := Instance) x with
  | none => rfl
  | some i =>
    have h := and_congr_right fun _ : WellFormed i => feasible_iff_lag i
    exact decide_eq_decide.mpr h

open Finset

private def square (i : ℕ) := (2 * i + 1) ^ 2

-- Every nonempty group of delays sits at the centre of its interval.
private theorem moment (D d : ℕ → ℕ) (n : ℕ) (hz : D 0 = 0)
    (hd : ∀ i < n, D (i + 1) = D i + d i)
    (hc : ∀ i < n, d i ≠ 0 → D i + D (i + 1) = 2 * i + 1) :
    3 * (∑ i ∈ range n, square i * d i) + ∑ i ∈ range n, d i ^ 3 = 4 * D n ^ 3 := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    have hp := ih (fun i hi => hd i (by omega)) (fun i hi => hc i (by omega))
    rw [sum_range_succ, sum_range_succ, Nat.mul_add, add_add_add_comm, hp]
    by_cases h : d n = 0
    · simp [hd n (by omega), h]
    · unfold square
      rw [← hc n (by omega) h, hd n (by omega)]
      ring

private theorem delays_unique (D d : ℕ → ℕ) (q : ℕ) (hz : D 0 = 0) (hq : D q = q)
    (hd : ∀ i < q, D (i + 1) = D i + d i)
    (hc : ∀ i < q, d i ≠ 0 → D i + D (i + 1) = 2 * i + 1)
    (ho : ∑ i ∈ range q, square i ≤ ∑ i ∈ range q, square i * d i) :
    ∀ i ≤ q, D i = i := by
  have hu := moment id (fun _ => 1) q rfl (fun _ _ => rfl) (by intros; simp; omega)
  simp only [id_eq, mul_one, one_pow, sum_const, card_range, smul_eq_mul] at hu
  have hm := moment D d q hz hd hc
  rw [hq] at hm
  have hpart : ∀ n ≤ q, ∑ i ∈ range n, d i = D n := by
    intro n hn
    induction n with
    | zero => simp [hz]
    | succ n ih => rw [sum_range_succ, ih (by omega), hd n (by omega)]
  have hs := (hpart q le_rfl).trans hq
  have hle (i : ℕ) (_ : i ∈ range q) : d i ≤ d i ^ 3 := Nat.le_self_pow (by decide) _
  have heq : ∑ i ∈ range q, d i = ∑ i ∈ range q, d i ^ 3 := by
    have := sum_le_sum hle
    omega
  have h1 (i : ℕ) (hi : i ∈ range q) : d i ≤ 1 := by
    have he := (sum_eq_sum_iff_of_le hle).mp heq i hi
    by_contra! h
    have := Nat.mul_le_mul_left (d i) (show 2 ≤ d i * d i by nlinarith)
    nlinarith
  have hsum : ∑ i ∈ range q, d i = ∑ _i ∈ range q, 1 := by simpa using hs
  intro n hn
  rw [← hpart n hn]
  exact (sum_congr rfl (fun i hi => (sum_eq_sum_iff_of_le h1).mp hsum i
    (range_mono hn hi))).trans (by simp)

private def prior (t x : ℕ) := if x < t ∧ x % 2 = t % 2 then 1 else 0

private theorem prior_full (t N : ℕ) (ht : t < N) :
    ∑ x ∈ range N, prior t x = t / 2 := by
  rw [← sum_range_add_sum_Ico _ ht.le, sum_eq_zero (s := Ico t N) (by
    intro x hx
    have := (mem_Ico.mp hx).1
    simp [prior, Nat.not_lt.mpr this]), add_zero]
  suffices ∀ n : ℕ, ∑ x ∈ range n, prior n x = n / 2 from this t
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [prior]
  | more n ih _ =>
    have eq : ∑ x ∈ range n, prior (n + 2) x = ∑ x ∈ range n, prior n x := by
      refine sum_congr rfl fun x hx => ?_
      have := mem_range.mp hx
      unfold prior
      split_ifs <;> omega
    rw [sum_range_succ, sum_range_succ, eq]
    have h := show prior (n + 2) (n + 1) = 0 by unfold prior; split <;> omega
    have g := show prior (n + 2) n = 1 by unfold prior; split <;> omega
    rw [h, g, ih]; omega

private theorem prior_rigid (t T l M : ℕ) (hl : M ∣ l)
    (hne : ∀ k < l, T + 2 * k ≠ t) : M ∣ ∑ k ∈ range l, prior t (T + 2 * k) := by
  by_cases h : T < t ∧ T % 2 = t % 2
  · have hall (k : ℕ) (hk : k ∈ range l) : prior t (T + 2 * k) = 1 := by
      have hk' := mem_range.mp hk
      have lt : T + 2 * k < t := by
        by_contra! hh
        exact hne ((t - T) / 2) (by omega) (by omega)
      unfold prior; split <;> omega
    rw [sum_congr rfl hall]; simpa using hl
  · rw [sum_eq_zero (by intro k _; unfold prior; split <;> omega)]
    exact dvd_zero _

-- At each frame job the rank on its parity lane, modulo M, counts just frame jobs:
-- a rigid item cannot straddle the frame job, and its size is a multiple of M.
private theorem frame_mod {α : Type} [Fintype α] {N L M : ℕ} (F : ℕ → ℕ) (T l : α → ℕ)
    (hF : ∀ j < L, F j < N) (hmono : ∀ i j, i < j → j < L → F i < F j)
    (hl : ∀ a, M ∣ l a) (hne : ∀ a k, k < l a → ∀ j < L, T a + 2 * k ≠ F j)
    (hfull : ∀ g : ℕ → ℕ, ∑ t ∈ range N, g t =
      ∑ j ∈ range L, g (F j) + ∑ a, ∑ k ∈ range (l a), g (T a + 2 * k))
    (j : ℕ) (hj : j < L) :
    F j / 2 ≡ (∑ r ∈ range j, if F r % 2 = F j % 2 then 1 else 0) [MOD M] := by
  rw [← prior_full _ N (hF j hj), hfull, ← sum_range_add_sum_Ico _ hj.le]
  have h0 : ∑ r ∈ Ico j L, prior (F j) (F r) = 0 := by
    refine sum_eq_zero fun r hr => ?_
    obtain ⟨hle, hlt⟩ := mem_Ico.mp hr
    have hg : F j ≤ F r := (eq_or_lt_of_le hle).elim (fun e => by rw [e])
      (fun h => (hmono j r h hlt).le)
    simp [prior, Nat.not_lt.mpr hg]
  have hv : M ∣ ∑ a, ∑ k ∈ range (l a), prior (F j) (T a + 2 * k) :=
    dvd_sum fun a _ => prior_rigid _ _ _ _ (hl a) fun k hk => hne a k hk j hj
  rw [h0, add_zero]
  have hp : ∑ r ∈ range j, prior (F j) (F r) =
      ∑ r ∈ range j, if F r % 2 = F j % 2 then 1 else 0 := by
    refine sum_congr rfl fun r hr => ?_
    simp [prior, hmono r j (mem_range.mp hr) hj]
  rw [hp]
  exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr hv)

private theorem switch_centre {M b q : ℕ} (F D : ℕ → ℕ)
    (hM : 2 * q + 1 < M) (hb : M ∣ b + 1)
    (hmod : ∀ j < (q + 1) * b + 2, F j / 2 ≡
      (∑ r ∈ range j, if F r % 2 = F j % 2 then 1 else 0) [MOD M])
    (i : ℕ) (hi : i < q) (hu : F ((i + 1) * b) = 2 * ((i + 1) * b) + D i)
    (hv : F ((i + 1) * b + 1) = 2 * ((i + 1) * b + 1) + D (i + 1))
    (hd : D i < D (i + 1)) (hq : D (i + 1) ≤ q) : D i + D (i + 1) = 2 * i + 1 := by
  let k := (i + 1) * b
  have hku : k ≤ (q + 1) * b := Nat.mul_le_mul_right _ (by omega)
  have ha := hmod k (by omega)
  have hc := hmod (k + 1) (by omega)
  change F k = 2 * k + D i at hu
  change F (k + 1) = 2 * (k + 1) + D (i + 1) at hv
  rw [sum_range_succ] at hc
  by_cases e : F k % 2 = F (k + 1) % 2
  · rw [← e, ite_eq_left rfl] at hc
    have h : F (k + 1) / 2 ≡ F k / 2 + 1 [MOD M] := hc.trans (ha.symm.add_right _)
    have g := (Nat.ModEq.refl (F k / 2 + 1)).add_left_cancel
      (show F k / 2 + 1 + (F (k + 1) / 2 - (F k / 2 + 1)) ≡ F k / 2 + 1 + 0 [MOD M] by
        rw [Nat.add_sub_of_le (by omega)]; exact h)
    have := g.eq_of_lt_of_lt (by omega) (by omega)
    omega
  · rw [ite_eq_right e, add_zero] at hc
    have hs := ha.add hc
    rw [← sum_add_distrib] at hs
    have hone (r : ℕ) (_ : r ∈ range k) :
        (if F r % 2 = F k % 2 then 1 else 0) +
          (if F r % 2 = F (k + 1) % 2 then 1 else 0) = 1 := by split_ifs <;> omega
    rw [sum_congr rfl hone, sum_const, card_range, smul_eq_mul, mul_one] at hs
    have hx : k + (1 + D i + D (i + 1)) ≡ k + (2 * (i + 1)) [MOD M] := by
      have hg : 2 * (F k / 2 + F (k + 1) / 2) ≡ 2 * k [MOD M] := hs.mul_left 2
      have hbk : M ∣ k + (i + 1) := by
        rw [show k + (i + 1) = (i + 1) * (b + 1) by unfold k; ring]
        exact dvd_mul_of_dvd_right hb _
      have hz := (Nat.modEq_zero_iff_dvd.mpr hbk).mul_left 2
      have hz' : k + (2 * (i + 1)) + k ≡ 0 [MOD M] := by
        rw [show k + (2 * (i + 1)) + k = 2 * (k + (i + 1)) by ring]; exact hz
      have he : 2 * k + (1 + D i + D (i + 1)) ≡ 0 [MOD M] := by
        apply (Nat.ModEq.refl (2 * k)).add_left_cancel
        rw [show 2 * k + (2 * k + (1 + D i + D (i + 1))) =
          2 * (F k / 2 + F (k + 1) / 2) by omega]
        exact hg
      apply (Nat.ModEq.refl k).add_right_cancel
      rw [show k + (1 + D i + D (i + 1)) + k = 2 * k + (1 + D i + D (i + 1)) by ring]
      exact he.trans hz'.symm
    have := ((Nat.ModEq.refl k).add_left_cancel hx).eq_of_lt_of_lt (by omega) (by omega)
    omega

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal (ExactFourBin arcsFrom)

private def modulus (q : ℕ) := 2 * q + 3
private def size (q B a : ℕ) := modulus q * (a + (B + 1))
private def width (q B : ℕ) := modulus q * (B + 4 * (B + 1)) - 1
private def period (b : ℕ) := 2 * b + 1
private def slot (b r k : ℕ) := r * period b + 1 + 2 * k
private def lane (b t : ℕ) := (t - 1) / period b

private theorem width_spec (q B : ℕ) : width q B + 1 = modulus q * (B + 4 * (B + 1)) := by
  unfold width modulus
  rw [Nat.sub_add_cancel (by nlinarith)]

private theorem size_pos (q B a : ℕ) : 2 ≤ size q B a := by
  unfold size modulus; nlinarith

private theorem slot_lane {k b : ℕ} (r : ℕ) (hk : k ≤ b) : lane b (slot b r k) = r := by
  unfold lane slot
  rw [show r * period b + 1 + 2 * k - 1 = r * period b + 2 * k by omega,
    Nat.mul_comm _ (period b), Nat.mul_add_div (show 0 < period b by unfold period; omega),
    Nat.div_eq_of_lt (show 2 * k < period b by unfold period; omega), add_zero]

private theorem hole {b p t : ℕ} (h0 : t ≠ 0) (ht : t < p * period b + 1)
    (hne : ∀ r < p, ∀ k < b, t ≠ r * period b + 2 * (k + 1)) :
    lane b t < p ∧ ∃ k ≤ b, t = slot b (lane b t) k := by
  have hp : 0 < period b := by unfold period; omega
  have hr : lane b t < p := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  have h1 := Nat.div_add_mod (t - 1) (period b)
  rw [Nat.mul_comm] at h1
  have h2 := Nat.mod_lt (t - 1) hp
  change lane b t * period b + (t - 1) % period b = t - 1 at h1
  have hp' : period b = 2 * b + 1 := rfl
  refine ⟨hr, ?_⟩
  let k := ((t - 1) % period b) / 2
  by_cases e : t = slot b (lane b t) k
  · exact ⟨k, by unfold k; omega, e⟩
  · unfold slot at e
    exact (hne _ hr k (by unfold k at *; omega) (by unfold k at *; omega)).elim

private theorem consecutive {b t : ℕ} (hb' : 0 < b) (h : ∃ k ≤ b, t = slot b (lane b t) k)
    (g : ∃ k ≤ b, t + 2 = slot b (lane b (t + 2)) k) : lane b (t + 2) = lane b t := by
  obtain ⟨k, hk, he⟩ := h
  obtain ⟨j, hj, hf⟩ := g
  by_cases hl : k < b
  · have e : t + 2 = slot b (lane b t) (k + 1) := by unfold slot at *; omega
    exact congrArg (lane b) e |>.trans (slot_lane _ hl)
  · have e : t + 2 = (lane b t + 1) * period b + 2 := by
      rw [Nat.succ_mul]; unfold slot at he; unfold period at *; omega
    have := show 1 < period b ∨ b = 0 by unfold period; omega
    rcases this with hp | hb
    · have hq : lane b (t + 2) = lane b t + 1 := by
        unfold lane at *
        rw [e, show ((t - 1) / period b + 1) * period b + 2 - 1 =
          ((t - 1) / period b + 1) * period b + 1 by omega,
          Nat.mul_comm _ (period b), Nat.mul_add_div (show 0 < period b by omega),
          Nat.div_eq_of_lt hp, add_zero]
      unfold slot at hf; rw [hq] at hf; omega
    · omega

private theorem unpack_bins (q B : ℕ) (as : List ℕ) (hlen : as.length = 4 * (q + 1))
    (hsum : as.sum = (q + 1) * B) (bin : Fin as.length → Fin (q + 1))
    (hle : ∀ r, ∑ i ∈ univ.filter (fun i => bin i = r), size q B (as.get i) ≤ width q B + 1) :
    ExactFourBin (q + 1) B as := by
  let s (r : Fin (q + 1)) := univ.filter fun i => bin i = r
  have hcap (r : Fin (q + 1)) : ∑ i ∈ s r, as.get i + (s r).card * (B + 1) ≤
      B + 4 * (B + 1) := by
    have h := hle r
    simp only [size, width_spec] at h
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at h
    exact Nat.le_of_mul_le_mul_left h (by unfold modulus; omega)
  have hc (r : Fin (q + 1)) (_ : r ∈ univ) : (s r).card ≤ 4 := by
    have := hcap r
    by_contra! h
    have := Nat.mul_le_mul_right (B + 1) (show 5 ≤ (s r).card by omega)
    omega
  have htot : ∑ r, (s r).card = ∑ _r : Fin (q + 1), 4 := by
    unfold s
    rw [sum_card_fiberwise_eq_card_filter]
    simp [hlen, mul_comm]
  have he (r : Fin (q + 1)) := (sum_eq_sum_iff_of_le hc).mp htot r (mem_univ r)
  refine ⟨bin, he, ?_⟩
  have hle' (r : Fin (q + 1)) (_ : r ∈ univ) : ∑ i ∈ s r, as.get i ≤ B := by
    have h := hcap r; rw [he] at h; omega
  have hsum' : ∑ r, ∑ i ∈ s r, as.get i = ∑ _r : Fin (q + 1), B := by
    unfold s
    rw [sum_fiberwise _ bin, ← List.sum_ofFn, List.ofFn_get]
    simp [hsum]
  exact fun r => (sum_eq_sum_iff_of_le hle').mp hsum' r (mem_univ r)

private theorem item_capacity {α : Type} [Fintype α] (b N L : ℕ) (F : ℕ → ℕ) (T l : α → ℕ)
    (hfull : ∀ g : ℕ → ℕ, ∑ t ∈ range N, g t =
      ∑ j ∈ range L, g (F j) + ∑ a, ∑ k ∈ range (l a), g (T a + 2 * k))
    (s : Finset α) (r : ℕ)
    (hslot : ∀ a ∈ s, ∀ k < l a, ∃ j ≤ b, T a + 2 * k = slot b r j) :
    ∑ a ∈ s, l a ≤ b + 1 := by
  let slots := (range (b + 1)).image (slot b r)
  let g := fun x => if x ∈ slots then 1 else 0
  calc
    ∑ a ∈ s, l a = ∑ a ∈ s, ∑ k ∈ range (l a), g (T a + 2 * k) := by
      refine sum_congr rfl fun a ha => ?_
      have h1 (k : ℕ) (hk : k ∈ range (l a)) : g (T a + 2 * k) = 1 := by
        obtain ⟨j, hj, e⟩ := hslot a ha k (mem_range.mp hk)
        exact ite_eq_left (mem_image.mpr ⟨j, mem_range.mpr (by omega), e.symm⟩)
      rw [sum_congr rfl h1]; simp
    _ ≤ ∑ a, ∑ k ∈ range (l a), g (T a + 2 * k) := sum_le_sum_of_subset (subset_univ _)
    _ ≤ ∑ t ∈ range N, g t := by rw [hfull]; exact Nat.le_add_left _ _
    _ = ((range N).filter (· ∈ slots)).card := by
      unfold g; rw [← sum_filter]; simp only [sum_const, smul_eq_mul, mul_one]
    _ ≤ slots.card := card_le_card fun _ ht => (mem_filter.mp ht).2
    _ ≤ b + 1 := card_image_le.trans (card_range _).le

private theorem rigid_packing (q B : ℕ) (as : List ℕ) (hlen : as.length = 4 * (q + 1))
    (hsum : as.sum = (q + 1) * B) (F : ℕ → ℕ) (T : Fin as.length → ℕ)
    (b : ℕ) (hb : b = width q B) (l : Fin as.length → ℕ) (hl : ∀ i, l i = size q B (as.get i))
    (h0 : F 0 = 0) (hend : F ((q + 1) * b + 1) = (q + 1) * period b + 1)
    (hfr : ∀ r < q + 1, ∀ k < b, F (r * b + k + 1) = r * period b + 2 * (k + 1))
    (ht : ∀ i k, k < l i → T i + 2 * k < (q + 1) * period b + 2)
    (hne : ∀ i k, k < l i → ∀ j < (q + 1) * b + 2, T i + 2 * k ≠ F j)
    (hfull : ∀ g : ℕ → ℕ, ∑ t ∈ range ((q + 1) * period b + 2), g t =
      ∑ j ∈ range ((q + 1) * b + 2), g (F j) + ∑ a, ∑ k ∈ range (l a), g (T a + 2 * k)) :
    ExactFourBin (q + 1) B as := by
  have hb' : 0 < b := by
    have h := width_spec q B; unfold modulus at h; nlinarith
  have mem (i : Fin as.length) (k : ℕ) (hk : k < l i) :
      lane b (T i + 2 * k) < q + 1 ∧
        ∃ j ≤ b, T i + 2 * k = slot b (lane b (T i + 2 * k)) j := by
    have hn := hne i k hk
    refine hole ?_ ?_ ?_
    · simpa [h0] using hn 0 (by omega)
    · have := ht i k hk; have h := hn ((q + 1) * b + 1) (by omega); omega
    · intro r hr j hj
      have hz := Nat.mul_le_mul_right b hr
      rw [Nat.succ_mul] at hz
      rw [← hfr r hr j hj]; exact hn _ (by omega)
  have mem0 (i : Fin as.length) := mem i 0 (by rw [hl]; have := size_pos q B (as.get i); omega)
  let bin : Fin as.length → Fin (q + 1) := fun i => ⟨lane b (T i), by simpa using (mem0 i).1⟩
  have same (i : Fin as.length) (k : ℕ) (hk : k < l i) : lane b (T i + 2 * k) = (bin i).val := by
    induction k with
    | zero => simp [bin]
    | succ k ih =>
      have e := (mem i (k + 1) hk).2
      rw [Nat.mul_succ, ← add_assoc] at e ⊢
      exact (consecutive hb' (mem i k (by omega)).2 e).trans (ih (by omega))
  apply unpack_bins q B as hlen hsum bin
  intro r
  rw [← hb]
  simp_rw [← hl]
  apply item_capacity _ _ _ _ _ _ hfull _ r.val
  intro i hi k hk
  have e := (mem i k hk).2
  rwa [same i k hk, (mem_filter.mp hi).2] at e

private def high (q : ℕ) := q * square q + 1
private def reward (q i : ℕ) := high q + square i
private def base (q N : ℕ) := 2 * ((N + 1) * (high q + square q + 1))
private def frameWeights (q b C : ℕ) :=
  List.replicate b C ++ (List.range q).flatMap (fun i =>
    [C + reward q i, C - reward q i] ++ List.replicate (b - 2) C) ++ [C, C]
private def itemWeights (q B C a : ℕ) :=
  [C - high q] ++ List.replicate (size q B a - 2) C ++ [C + high q]
private def chainMask (n : ℕ) := List.replicate (n - 1) true ++ [false]
private def toLag (q B : ℕ) (as : List ℕ) : Instance :=
  let b := width q B
  let N := (q + 1) * period b + 2
  let C := base q N
  let K := (C / 2) * (N * (N + 3)) + 2 * high q * ((q + 1) * (b + 1) - as.length) -
    3 * ∑ i ∈ range q, reward q i
  let mask := chainMask ((q + 1) * b + 2) ++ as.flatMap (fun a => chainMask (size q B a))
  (frameWeights q b C ++ as.flatMap (itemWeights q B C), arcsFrom 0 mask, K)

-- The shape forced by the objective before using modular rigidity.
private structure Packed (q b : ℕ) {α : Type} [Fintype α] (l : α → ℕ) where
  F : ℕ → ℕ
  T : α → ℕ
  D : ℕ → ℕ
  d : ℕ → ℕ
  zero : D 0 = 0
  total : D q = q
  steps : ∀ i < q, D (i + 1) = D i + d i
  bonus : ∑ i ∈ range q, square i ≤ ∑ i ∈ range q, square i * d i
  start : F 0 = 0
  finish : F ((q + 1) * b + 1) = (q + 1) * period b + 1
  blocks : ∀ r < q + 1, ∀ k < b, F (r * b + k + 1) = 2 * (r * b + k + 1) + D r
  mono : ∀ i j, i < j → j < (q + 1) * b + 2 → F i < F j
  bounded : ∀ j < (q + 1) * b + 2, F j < (q + 1) * period b + 2
  item : ∀ i k, k < l i → T i + 2 * k < (q + 1) * period b + 2
  disjoint : ∀ i k, k < l i → ∀ j < (q + 1) * b + 2, T i + 2 * k ≠ F j
  full : ∀ g : ℕ → ℕ, ∑ t ∈ range ((q + 1) * period b + 2), g t =
    ∑ j ∈ range ((q + 1) * b + 2), g (F j) + ∑ a, ∑ k ∈ range (l a), g (T a + 2 * k)

private theorem packed_to_bins (q B : ℕ) (as : List ℕ) (hlen : as.length = 4 * (q + 1))
    (hsum : as.sum = (q + 1) * B)
    (s : Packed q (width q B) (fun i : Fin as.length => size q B (as.get i))) :
    ExactFourBin (q + 1) B as := by
  let b := width q B
  have hb : 0 < b := by
    have h := width_spec q B; unfold modulus at h; unfold b; nlinarith
  have hm := frame_mod (M := modulus q) s.F s.T _ s.bounded s.mono
    (fun a => dvd_mul_right _ _) s.disjoint s.full
  have hq (i : ℕ) (hi : i ≤ q) : s.D i ≤ q := by
    induction hi using Nat.decreasingInduction with
    | self => exact s.total.le
    | of_succ i hi ih => rw [s.steps i hi] at ih; omega
  have he := delays_unique s.D s.d q s.zero s.total s.steps (fun i hi hn => by
    apply switch_centre (b := b) s.F s.D (by unfold modulus; omega) _ hm i hi _ _ _ (hq _ hi)
    · rw [show b = width q B from rfl, width_spec]; exact dvd_mul_right _ _
    · have h := s.blocks i (by omega) (b - 1) (by omega)
      change s.F (i * b + (b - 1) + 1) = 2 * (i * b + (b - 1) + 1) + s.D i at h
      rw [Nat.succ_mul]; rwa [show i * b + (b - 1) + 1 = i * b + b by omega] at h
    · exact s.blocks (i + 1) (by omega) 0 hb
    · rw [s.steps i hi]; omega) s.bonus
  refine rigid_packing q B as hlen hsum s.F s.T b rfl _ (fun _ => rfl) s.start s.finish ?_
    s.item s.disjoint s.full
  intro r hr k hk
  rw [s.blocks r hr k hk, he r (by omega)]
  unfold period b; ring

private def jump (b : ℕ) (F : ℕ → ℕ) (i : ℕ) :=
  F ((i + 1) * b + 1) - F ((i + 1) * b) - 2

private def slack (n : ℕ) (I : ℕ → ℕ) := I (n - 1) - I 0 - 2 * (n - 1)

private theorem path_bound (n : ℕ) (F : ℕ → ℕ) (h : ∀ k, k + 1 < n → F k + 2 ≤ F (k + 1))
    (i j : ℕ) (hij : i ≤ j) (hj : j < n) : F i + 2 * j ≤ F j + 2 * i := by
  induction hij with
  | refl => exact le_rfl
  | @step j _ ih =>
    have := ih (by omega); have := h j hj
    rw [Nat.succ_eq_add_one]; omega

private theorem slack_zero (n : ℕ) (F : ℕ → ℕ) (h : ∀ k, k + 1 < n → F k + 2 ≤ F (k + 1))
    (hs : slack n F = 0) (k : ℕ) (hk : k < n) : F k = F 0 + 2 * k := by
  have := path_bound n F h 0 k (by omega) hk
  have := path_bound n F h k (n - 1) (by omega) (by omega)
  unfold slack at hs; omega

private theorem jump_prefix (q b : ℕ) (hb : 0 < b) (F : ℕ → ℕ)
    (hg : ∀ k, k + 1 < (q + 1) * b + 2 → F k + 2 ≤ F (k + 1))
    (r : ℕ) (hr : r ≤ q) :
    F 0 + 2 * (r * b + 1) + ∑ i ∈ range r, jump b F i ≤ F (r * b + 1) := by
  induction r with
  | zero => simpa using hg 0 (by omega)
  | succ r ih =>
    have hi := ih (by omega)
    have le := Nat.mul_le_mul_right b (show r + 1 ≤ q + 1 by omega)
    have h := path_bound _ F hg (r * b + 1) ((r + 1) * b) (by rw [Nat.succ_mul]; omega)
      (by omega)
    have := hg ((r + 1) * b) (by omega)
    rw [sum_range_succ]; unfold jump at hi ⊢; omega

private theorem jump_suffix (q b : ℕ) (hb : 0 < b) (F : ℕ → ℕ)
    (hg : ∀ k, k + 1 < (q + 1) * b + 2 → F k + 2 ≤ F (k + 1))
    (r : ℕ) (hr : r ≤ q) :
    F ((r + 1) * b) + 2 * ((q + 1) * b + 1) + ∑ i ∈ range q, jump b F i ≤
      F ((q + 1) * b + 1) + 2 * ((r + 1) * b) + ∑ i ∈ range r, jump b F i := by
  induction hr using Nat.decreasingInduction with
  | self => have := hg ((q + 1) * b) (by omega); omega
  | of_succ i hi ih =>
    have le := Nat.mul_le_mul_right b (show i + 1 + 1 ≤ q + 1 by omega)
    have h := path_bound _ F hg ((i + 1) * b + 1) ((i + 1 + 1) * b)
      (by rw [Nat.succ_mul (i + 1)]; omega) (by omega)
    have := hg ((i + 1) * b) (by rw [Nat.succ_mul (i + 1)] at le; omega)
    rw [sum_range_succ] at ih; unfold jump at ih ⊢; omega

private theorem jump_bound (q b : ℕ) (hb : 0 < b) (F : ℕ → ℕ)
    (hg : ∀ k, k + 1 < (q + 1) * b + 2 → F k + 2 ≤ F (k + 1)) :
    F 0 + 2 * ((q + 1) * b + 1) + ∑ i ∈ range q, jump b F i ≤ F ((q + 1) * b + 1) := by
  have hp := jump_prefix q b hb F hg q le_rfl
  have := path_bound _ F hg (q * b + 1) ((q + 1) * b + 1) (by rw [Nat.succ_mul]; omega) (by omega)
  omega

private theorem force_objective (q N e x : ℕ) (hN : 0 < N) (d : ℕ → ℕ)
    (hs : ∑ i ∈ range q, d i ≤ q + e)
    (ho : base q N / 2 * e + high q * x + ∑ i ∈ range q, reward q i ≤
      ∑ i ∈ range q, reward q i * d i) :
    e = 0 ∧ x = 0 ∧ ∑ i ∈ range q, d i = q ∧
      ∑ i ∈ range q, square i ≤ ∑ i ∈ range q, square i * d i := by
  have hsq (i : ℕ) (hi : i ∈ range q) : square i ≤ square q :=
    Nat.pow_le_pow_left (by have := mem_range.mp hi; omega) _
  have hb := sum_le_sum (fun i hi => Nat.mul_le_mul_right (d i) (hsq i hi))
  rw [← mul_sum] at hb
  have hsmall := hb.trans (Nat.mul_le_mul_left (square q) hs)
  rw [Nat.mul_add, Nat.mul_comm (square q) q] at hsmall
  simp only [reward, Nat.add_mul, sum_add_distrib, sum_const, card_range, smul_eq_mul,
    ← mul_sum] at ho
  have hbig := Nat.mul_le_mul_left (high q) hs
  rw [Nat.mul_add, Nat.mul_comm (high q) q] at hbig
  have hC : 2 * high q + square q ≤ base q N / 2 := by
    unfold base; rw [Nat.mul_div_cancel_left _ (by decide)]
    have h := Nat.mul_le_mul_right (high q + square q + 1) (show 2 ≤ N + 1 by omega)
    omega
  have hH : high q = q * square q + 1 := rfl
  have he : e = 0 := by
    by_contra! hn
    have hgap : high q + square q + 1 + q * square q ≤ base q N / 2 := by omega
    have hgap' := Nat.mul_le_mul_right e hgap
    have hge := Nat.mul_le_mul_left (q * square q) (show 1 ≤ e by omega)
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul] at hgap'
    omega
  subst e
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] at hs ho hsmall hbig
  have hx : x = 0 := by
    by_contra! hn
    have := Nat.mul_le_mul_left (high q) (show 1 ≤ x by omega)
    omega
  have heq : ∑ i ∈ range q, d i = q := by
    by_contra! hn
    have h := Nat.mul_le_mul_left (high q) (show (∑ i ∈ range q, d i) + 1 ≤ q by omega)
    rw [Nat.mul_succ, Nat.mul_comm (high q) q] at h
    omega
  rw [heq, Nat.mul_comm (high q) q] at ho
  exact ⟨rfl, hx, heq, by omega⟩

private structure Timetable (q b : ℕ) {α : Type} [Fintype α] (l : α → ℕ) where
  F : ℕ → ℕ
  I : α → ℕ → ℕ
  e : ℕ
  frameStep : ∀ k, k + 1 < (q + 1) * b + 2 → F k + 2 ≤ F (k + 1)
  itemStep : ∀ i k, k + 1 < l i → I i k + 2 ≤ I i (k + 1)
  bound : ∀ j < (q + 1) * b + 2, F j < (q + 1) * period b + 2 + e
  itemBound : ∀ i k, k < l i → I i k < (q + 1) * period b + 2 + e
  disjoint : ∀ i k, k < l i → ∀ j < (q + 1) * b + 2, I i k ≠ F j
  full : e = 0 → ∀ g : ℕ → ℕ, ∑ t ∈ range ((q + 1) * period b + 2), g t =
    ∑ j ∈ range ((q + 1) * b + 2), g (F j) + ∑ a, ∑ k ∈ range (l a), g (I a k)
  cost : base q ((q + 1) * period b + 2) / 2 * e + high q * (∑ a, slack (l a) (I a)) +
    ∑ i ∈ range q, reward q i ≤ ∑ i ∈ range q, reward q i * jump b F i

private theorem timetable_packed {α : Type} [Fintype α] {q b : ℕ} (hb : 0 < b) {l : α → ℕ}
    (s : Timetable q b l) : Nonempty (Packed q b l) := by
  have hbnd := jump_bound q b hb s.F s.frameStep
  have hlast := s.bound ((q + 1) * b + 1) (by omega)
  have hN : (q + 1) * period b + 2 = 2 * ((q + 1) * b + 1) + q + 1 := by
    unfold period; ring
  obtain ⟨he, hx, htot, hs⟩ := force_objective q _ _ _ (by omega) (jump b s.F) (by omega) s.cost
  have hz (a : α) (k : ℕ) (hk : k < l a) : s.I a k = s.I a 0 + 2 * k :=
    slack_zero _ _ (s.itemStep a) ((sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hx
      a (mem_univ a)) k hk
  refine ⟨⟨s.F, fun i => s.I i 0, fun r => ∑ i ∈ range r, jump b s.F i, jump b s.F,
    by simp, htot, fun i _ => sum_range_succ _ _, hs, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr k hk
    have hlo := jump_prefix q b hb s.F s.frameStep r (by omega)
    have hhi := jump_suffix q b hb s.F s.frameStep r (by omega)
    have hu := Nat.mul_le_mul_right b hr
    rw [Nat.succ_mul r] at hu hhi
    have := path_bound _ s.F s.frameStep (r * b + 1) (r * b + k + 1) (by omega) (by omega)
    have := path_bound _ s.F s.frameStep (r * b + k + 1) (r * b + b) (by omega) (by omega)
    omega
  · intro i j h h'
    have := path_bound _ s.F s.frameStep i j h.le h'; omega
  · intro j hj; have := s.bound j hj; omega
  · intro i k hk; rw [← hz i k hk]; have := s.itemBound i k hk; omega
  · intro i k hk; rw [← hz i k hk]; exact s.disjoint i k hk
  · intro g
    rw [s.full he]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ => sum_congr rfl fun k hk =>
      congrArg g (hz i k (mem_range.mp hk)))

private def standard (q b j : ℕ) := 2 * j + min q ((j - 1) / b)

private theorem standard_step (q b j : ℕ) : standard q b j + 2 ≤ standard q b (j + 1) := by
  have : (j - 1) / b ≤ (j + 1 - 1) / b := Nat.div_le_div_right (by omega)
  unfold standard; omega

private theorem standard_last (q b : ℕ) (hb : 0 < b) :
    standard q b ((q + 1) * b + 1) = (q + 1) * period b + 1 := by
  unfold standard period
  rw [Nat.add_sub_cancel, Nat.mul_div_cancel _ hb, min_eq_left (by omega)]; ring

private theorem standard_jump (q b : ℕ) (hb : 0 < b) (i : ℕ) (hi : i < q) :
    jump b (standard q b) i = 1 := by
  have ha : ((i + 1) * b - 1) / b = i := by
    apply Nat.div_eq_of_lt_le (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
  unfold jump standard
  rw [ha, Nat.add_sub_cancel, Nat.mul_div_cancel _ hb]; omega

private theorem standard_ne_slot (q b : ℕ) (hb : 0 < b) {j r k : ℕ}
    (hj : j < (q + 1) * b + 2) (hr : r < q + 1) (hk : k ≤ b) :
    slot b r k ≠ standard q b j := by
  have hbound := Nat.mul_le_mul_right (period b) hr
  rw [Nat.succ_mul r] at hbound
  by_cases hz : j = 0
  · simp [hz, slot, standard]
  by_cases he : j = (q + 1) * b + 1
  · rw [he, standard_last q b hb]
    unfold slot; unfold period at *; omega
  let u := (j - 1) / b
  have hu : u < q + 1 := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
  have hv := Nat.div_add_mod (j - 1) b
  rw [Nat.mul_comm] at hv
  change u * b + _ = _ at hv
  have hm := Nat.mod_lt (j - 1) hb
  have hf : standard q b j = u * period b + 2 * ((j - 1) % b + 1) := by
    change 2 * j + min q u = _
    rw [min_eq_right (by omega)]
    unfold period; rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm u 2,
      Nat.mul_assoc]; omega
  have hl : lane b (standard q b j) = u := by
    rw [hf]
    unfold lane
    rw [show u * period b + 2 * ((j - 1) % b + 1) - 1 =
      u * period b + (2 * ((j - 1) % b) + 1) by omega, Nat.mul_comm u (period b),
      Nat.mul_add_div (show 0 < period b by unfold period; omega),
      Nat.div_eq_of_lt (show 2 * ((j - 1) % b) + 1 < period b by unfold period; omega), add_zero]
  intro e
  have her := slot_lane r hk
  rw [e, hl] at her
  rw [hf, her] at e; unfold slot at e; omega

private def offset {n p : ℕ} (bin : Fin n → Fin p) (l : Fin n → ℕ) (i : Fin n) :=
  ∑ j ∈ univ.filter (fun j => bin j = bin i ∧ j < i), l j

private theorem offset_bound {n p : ℕ} (bin : Fin n → Fin p) (l : Fin n → ℕ) (i : Fin n)
    (s : Finset (Fin n)) (hi : i ∈ s) (hsub : ∀ j, bin j = bin i → j < i → j ∈ s) :
    offset bin l i + l i ≤ ∑ j ∈ s, l j := by
  let t := univ.filter (fun j => bin j = bin i ∧ j < i)
  have h : insert i t ⊆ s := by
    intro j hj
    rcases mem_insert.mp hj with rfl | h
    · exact hi
    · exact hsub _ (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
  have H := sum_le_sum_of_subset (f := l) h
  rw [sum_insert (by simp [t]), add_comm] at H; exact H

private structure Placed (q b : ℕ) {α : Type} (l : α → ℕ) where
  T : α → ℕ
  item : ∀ i k, k < l i → T i + 2 * k < (q + 1) * period b + 2
  apart : ∀ i k, k < l i → ∀ j < (q + 1) * b + 2, T i + 2 * k ≠ standard q b j
  inj : ∀ i k, k < l i → ∀ i' k', k' < l i' → T i + 2 * k = T i' + 2 * k' → i = i'

private theorem place_bins (q B : ℕ) (as : List ℕ) (hbin : ExactFourBin (q + 1) B as) :
    Nonempty (Placed q (width q B) (fun i : Fin as.length => size q B (as.get i))) := by
  obtain ⟨bin, hc, hs⟩ := hbin
  let b := width q B
  let l := fun i : Fin as.length => size q B (as.get i)
  have hb : 0 < b := by have h := width_spec q B; unfold modulus at h; unfold b; nlinarith
  have hsum (r : Fin (q + 1)) : ∑ i ∈ univ.filter (fun i => bin i = r), l i = b + 1 := by
    unfold l size b
    rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hs r, hc r, width_spec]
  have hle (i) : offset bin l i + l i ≤ b + 1 := by
    rw [← hsum (bin i)]
    apply offset_bound _ _ _ _ (by simp)
    exact fun j hj _ => by simp [hj]
  have sep (i j) (he : bin i = bin j) (hij : i < j) : offset bin l i + l i ≤ offset bin l j := by
    unfold offset at *
    apply offset_bound _ _ _ _ (by simp [he, hij])
    intro a ha ha'; simp [ha, he, ha'.trans hij]
  let T := fun i => slot b (bin i).1 (offset bin l i)
  have ht (i k) : T i + 2 * k = slot b (bin i).1 (offset bin l i + k) := by
    unfold T slot; ring
  have sub (i k) (hk : k < l i) : offset bin l i + k ≤ b := by have := hle i; omega
  refine ⟨⟨T, ?_, ?_, ?_⟩⟩
  · intro i k hk
    have h := Nat.mul_le_mul_right (period b) (bin i).isLt
    rw [Nat.succ_mul] at h
    have := sub i k hk
    rw [ht]; unfold slot; unfold period b at h ⊢; omega
  · intro i k hk j hj
    rw [ht]; exact standard_ne_slot q b hb hj (bin i).isLt (sub i k hk)
  · intro i k hk j m hm e
    rw [ht, ht] at e
    have he : bin i = bin j := by
      have he' := congrArg (lane b) e
      rw [slot_lane _ (sub i k hk), slot_lane _ (sub j m hm)] at he'
      exact Fin.ext he'
    unfold slot at e; rw [he] at e
    rcases lt_trichotomy i j with h | h | h
    · have := sep i j he h; change k < l i at hk; omega
    · exact h
    · have := sep j i he.symm h; change m < l j at hm; omega

private def bill (w : List ℕ) (S : ℕ → ℕ) : ℕ :=
  ∑ k ∈ range w.length, w.getD k 0 * (S k + 2)

private theorem bill_append (v w : List ℕ) (S : ℕ → ℕ) :
    bill (v ++ w) S = bill v S + bill w (fun k => S (v.length + k)) := by
  unfold bill
  rw [List.length_append, sum_range_add]
  congr 1
  · refine sum_congr rfl fun k hk => ?_
    have h := mem_range.mp hk
    simp [List.getD, List.getElem?_append_left h]
  · refine sum_congr rfl fun k hk => ?_
    simp [List.getD, List.getElem?_append_right (show v.length ≤ v.length + k by omega)]

private theorem bill_const (C n : ℕ) (S : ℕ → ℕ) :
    bill (List.replicate n C) S = C * ∑ k ∈ range n, (S k + 2) := by
  unfold bill; rw [List.length_replicate, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  simp [List.getD, mem_range.mp hk]

private theorem bill_block (A C n : ℕ) (S : ℕ → ℕ) (ha : A ≤ C) (hn : 2 ≤ n)
    (hs : S 0 + 2 ≤ S 1) :
    bill ([C + A, C - A] ++ List.replicate (n - 2) C) S + A * (2 + (S 1 - S 0 - 2)) =
      bill (List.replicate n C) S := by
  conv_rhs => rw [show List.replicate n C = [C, C] ++ List.replicate (n - 2) C by
    conv_lhs => rw [show n = (n - 2) + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]
    rfl]
  rw [bill_append, bill_append]
  have he : ∀ x y, bill [x, y] S = x * (S 0 + 2) + y * (S 1 + 2) := by
    intros; simp [bill, sum_range_succ]
  rw [he, he]
  simp only [List.length_cons, List.length_nil]
  nlinarith [congrArg (A * ·) (show 2 + (S 1 - S 0 - 2) + S 0 = S 1 by omega),
    congrArg (· * (S 1 + 2)) (Nat.sub_add_cancel ha)]

private theorem bill_item (q B C a : ℕ) (S : ℕ → ℕ) (hc : high q ≤ C)
    (h : ∀ k, k + 1 < size q B a → S k + 2 ≤ S (k + 1)) :
    bill (itemWeights q B C a) S = C * (∑ k ∈ range (size q B a), (S k + 2)) +
      high q * (2 * (size q B a - 1) + slack (size q B a) S) := by
  let n := size q B a
  have hn : 2 ≤ n := size_pos q B a
  have hv : List.replicate n C = [C] ++ List.replicate (n - 2) C ++ [C] := by
    have e := List.replicate_add (n := n - 2) (m := 1) (a := C)
    rw [List.append_assoc, ← show List.replicate 1 C = [C] from rfl]
    rw [← List.replicate_add, ← List.replicate_add, show 1 + (n - 2 + 1) = n by omega]
  rw [← bill_const, hv]
  unfold itemWeights
  simp only [bill_append, List.length_append, List.length_replicate, List.length_singleton]
  have he : ∀ x (f : ℕ → ℕ), bill [x] f = x * (f 0 + 2) := by intros; simp [bill]
  simp only [he, Nat.add_zero]
  have h0 := path_bound n S h 0 (n - 1) (by omega) (by omega)
  have h1 : 1 + (size q B a - 2) = n - 1 := by change 1 + (n - 2) = n - 1; omega
  have h2 : 2 * (size q B a - 1) + slack (size q B a) S + S 0 = S (n - 1) := by
    change 2 * (n - 1) + slack n S + S 0 = _; unfold slack; omega
  rw [h1]
  unfold n at h2 ⊢
  nlinarith [congrArg (high q * ·) h2, congrArg (· * (S 0 + 2)) (Nat.sub_add_cancel hc)]

private theorem bill_frame (q b C : ℕ) (S : ℕ → ℕ) (hb : 2 ≤ b)
    (hc : ∀ i < q, reward q i ≤ C) (hs : ∀ k, k + 1 < (q + 1) * b + 2 → S k + 2 ≤ S (k + 1)) :
    (frameWeights q b C).length = (q + 1) * b + 2 ∧
    bill (frameWeights q b C) S + ∑ i ∈ range q, reward q i * (2 + jump b S i) =
      C * ∑ k ∈ range ((q + 1) * b + 2), (S k + 2) := by
  let w := fun n => List.replicate b C ++ (List.range n).flatMap (fun i =>
    [C + reward q i, C - reward q i] ++ List.replicate (b - 2) C)
  have h (n : ℕ) (hn : n ≤ q) : (w n).length = (n + 1) * b ∧
      bill (w n) S + ∑ i ∈ range n, reward q i * (2 + jump b S i) =
        bill (List.replicate ((n + 1) * b) C) S := by
    induction n with
    | zero => simp [w]
    | succ n ih =>
      obtain ⟨hl, he⟩ := ih (by omega)
      have hw : w (n + 1) = w n ++
          ([C + reward q n, C - reward q n] ++ List.replicate (b - 2) C) := by
        simp [w, List.range_succ, List.append_assoc]
      have hle := Nat.mul_le_mul_right b (show n + 1 ≤ q + 1 by omega)
      have he' := bill_block (reward q n) C b (fun k => S ((n + 1) * b + k)) (hc n hn) hb
        (hs ((n + 1) * b) (by omega))
      rw [hw, Nat.succ_mul (n + 1), List.replicate_add, List.length_append, hl,
        bill_append (w n), bill_append (List.replicate ((n + 1) * b) C), hl,
        List.length_replicate, sum_range_succ]
      constructor
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        omega
      · simp only [Nat.add_zero] at he'
        rw [add_add_add_comm, he]; exact congrArg (_ + ·) he'
  obtain ⟨hl, he⟩ := h q le_rfl
  change (w q ++ [C, C]).length = _ ∧ bill (w q ++ [C, C]) S + _ = _
  rw [← bill_const, List.replicate_add, List.length_append, hl, bill_append (w q),
    bill_append (List.replicate ((q + 1) * b) C), hl, List.length_replicate, add_right_comm, he]
  exact ⟨rfl, rfl⟩

private def mass (q B : ℕ) (as : List ℕ) := (as.map (size q B)).sum
private def pos (q B : ℕ) (as : List ℕ) (i : Fin as.length) := mass q B (as.take i.val)

private theorem mass_eq (q B : ℕ) (as : List ℕ) (hlen : as.length = 4 * (q + 1))
    (hsum : as.sum = (q + 1) * B) : mass q B as = (q + 1) * (width q B + 1) := by
  have h (xs : List ℕ) : mass q B xs = modulus q * (xs.sum + xs.length * (B + 1)) := by
    induction xs with
    | nil => simp [mass]
    | cons a xs ih =>
      rw [show mass q B (a :: xs) = size q B a + mass q B xs by rfl, ih,
        List.length_cons, List.sum_cons]; unfold size; ring
  rw [h, hlen, hsum, width_spec]; ring

private theorem pos_end (q B : ℕ) (as : List ℕ) (i : Fin as.length) :
    pos q B as i + size q B (as.get i) = mass q B (as.take (i.val + 1)) := by
  unfold pos mass
  rw [List.take_succ_eq_append_getElem i.isLt, List.map_append, List.sum_append]; rfl

private theorem sum_cons (a : ℕ) (as : List ℕ) (f : Fin (a :: as).length → ℕ) :
    ∑ i, f i = f 0 + ∑ i : Fin as.length, f i.succ := Fin.sum_univ_succ f

private theorem exists_cons (a : ℕ) (as : List ℕ) (f : Fin (a :: as).length → Prop) :
    (∃ i, f i) ↔ f 0 ∨ ∃ i : Fin as.length, f i.succ := Fin.exists_fin_succ

private theorem pos_le (q B : ℕ) (as : List ℕ) (i : Fin as.length) :
    pos q B as i + size q B (as.get i) ≤ mass q B as := by
  rw [pos_end]
  have h := congrArg (mass q B) (List.take_append_drop (i.val + 1) as)
  simp only [mass, List.map_append, List.sum_append] at h
  unfold mass; omega

private theorem pos_sep (q B : ℕ) (as : List ℕ) (i j : Fin as.length) (h : i < j) :
    pos q B as i + size q B (as.get i) ≤ pos q B as j := by
  rw [pos_end]
  have h' := congrArg (mass q B) (List.take_append_drop (i.val + 1) (as.take j.val))
  simp only [List.take_take, min_eq_left (show i.val + 1 ≤ j.val from h), mass,
    List.map_append, List.sum_append] at h'
  unfold pos mass; omega

private theorem sum_mass (q B : ℕ) (as : List ℕ) (g : ℕ → ℕ) :
    ∑ k ∈ range (mass q B as), g k =
      ∑ i : Fin as.length, ∑ j ∈ range (size q B (as.get i)), g (pos q B as i + j) := by
  induction as generalizing g with
  | nil => simp [mass]
  | cons a as ih =>
    rw [show mass q B (a :: as) = size q B a + mass q B as by rfl, sum_range_add, ih,
      sum_cons a as]
    simp [pos, mass, Nat.add_assoc]

private theorem pos_cover (q B : ℕ) (as : List ℕ) (k : ℕ) (hk : k < mass q B as) :
    ∃ i : Fin as.length, ∃ j < size q B (as.get i), k = pos q B as i + j := by
  by_contra! hn
  have h := sum_mass q B as (fun x => if k = x then 1 else 0)
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr hk), sum_eq_zero (fun i _ =>
    sum_eq_zero fun j hj => ite_eq_right (hn i j (mem_range.mp hj)))] at h
  omega

private theorem item_len (q B C a : ℕ) : (itemWeights q B C a).length = size q B a := by
  have := size_pos q B a
  simp only [itemWeights, List.length_append, List.length_replicate, List.length_singleton]; omega

private theorem item_lengths (q B C : ℕ) (as : List ℕ) :
    (as.flatMap (itemWeights q B C)).length = mass q B as := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [List.flatMap_cons, List.length_append, item_len, ih]; rfl

private theorem bill_items (q B C : ℕ) (as : List ℕ) (S : ℕ → ℕ) (hc : high q ≤ C)
    (hs : ∀ i : Fin as.length, ∀ k, k + 1 < size q B (as.get i) →
      S (pos q B as i + k) + 2 ≤ S (pos q B as i + (k + 1))) :
    bill (as.flatMap (itemWeights q B C)) S = C * (∑ k ∈ range (mass q B as), (S k + 2)) +
      high q * (2 * (mass q B as - as.length) + ∑ i : Fin as.length,
        slack (size q B (as.get i)) (fun k => S (pos q B as i + k))) := by
  induction as generalizing S with
  | nil => simp [bill, mass]
  | cons a as ih =>
    have h0 := bill_item q B C a S hc (by simpa [pos, mass] using hs 0)
    have h1 := ih (fun k => S (size q B a + k)) (by
      intro i; simpa [pos, mass, Nat.add_assoc] using hs i.succ)
    have hm : as.length ≤ mass q B as := by
      have he := sum_mass q B as (fun _ => 1)
      have h := sum_le_sum (s := (univ : Finset (Fin as.length))) (f := fun _ => 1)
        (g := fun i => size q B (as.get i)) (fun i _ => (size_pos _ _ _).trans' (by decide))
      simp at he h; omega
    have he : size q B a + mass q B as - (a :: as).length =
        (size q B a - 1) + (mass q B as - as.length) := by
      have := size_pos q B a; rw [List.length_cons]; omega
    rw [List.flatMap_cons, bill_append, item_len, h0, h1,
      show mass q B (a :: as) = size q B a + mass q B as by rfl,
      sum_range_add, sum_cons a as, he]
    simp [pos, mass, Nat.add_assoc]
    ring

private theorem arcs_block (n j : ℕ) (tail : List Bool) (e : ℕ × ℕ) :
    e ∈ arcsFrom j (chainMask (n + 1) ++ tail) ↔
      (∃ k < n, e = (j + k, j + k + 1)) ∨ e ∈ arcsFrom (j + (n + 1)) tail := by
  induction n generalizing j with
  | zero => simp [chainMask, arcsFrom]
  | succ n ih =>
    rw [show chainMask (n + 1 + 1) ++ tail = true :: (chainMask (n + 1) ++ tail) by
      simp [chainMask, List.replicate_succ], arcsFrom, ite_eq_left rfl, List.mem_cons, ih]
    rw [show j + 1 + (n + 1) = j + (n + 1 + 1) by omega, ← or_assoc]
    apply or_congr_left
    constructor
    · rintro (he | ⟨k, hk, he⟩)
      · exact ⟨0, by omega, he⟩
      · exact ⟨k + 1, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using he⟩
    · rintro ⟨k, hk, he⟩
      cases k with
      | zero => exact Or.inl he
      | succ k => exact Or.inr ⟨k, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using he⟩

private theorem arcs_chain (n j : ℕ) (hn : 1 ≤ n) (tail : List Bool) (e : ℕ × ℕ) :
    e ∈ arcsFrom j (chainMask n ++ tail) ↔
      (∃ k, k + 1 < n ∧ e = (j + k, j + k + 1)) ∨ e ∈ arcsFrom (j + n) tail := by
  cases n with
  | zero => omega
  | succ n => simpa only [Nat.succ_lt_succ_iff] using arcs_block n j tail e

private theorem arcs_items (q B j : ℕ) (as : List ℕ) (e : ℕ × ℕ) :
    e ∈ arcsFrom j (as.flatMap (fun a => chainMask (size q B a))) ↔
      ∃ i : Fin as.length, ∃ k, k + 1 < size q B (as.get i) ∧
        e = (j + (pos q B as i + k), j + (pos q B as i + k) + 1) := by
  induction as generalizing j with
  | nil => simp [arcsFrom]
  | cons a as ih =>
    rw [List.flatMap_cons, arcs_chain _ _ (by have := size_pos q B a; omega), ih,
      exists_cons a as]
    simp [pos, mass, Nat.add_assoc]

private theorem lag_flat (i : Instance)
    (ha : ∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length) :
    LagFeasible i ↔ ∃ S : ℕ → ℕ, Set.InjOn S (range i.1.length) ∧
      (∀ e ∈ i.2.1, S e.1 + 2 ≤ S e.2) ∧ bill i.1 S ≤ i.2.2 := by
  have hb (S : ℕ → ℕ) :
      bill i.1 S = ∑ j : Job i, weight i j * (S j + 1 + 1) := by
    unfold bill
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    simp [weight, List.getD, j.isLt]
  constructor
  · rintro ⟨S, h, harc, hk⟩
    let t := fun k => if hk : k < i.1.length then S ⟨k, hk⟩ else 0
    have he (j : Job i) : t j = S j := by simp [t, j.isLt]
    refine ⟨t, ?_, ?_, ?_⟩
    · intro a h₁ b h₂ h₃
      have hh := @h.1 ⟨a, mem_range.mp h₁⟩ ⟨b, mem_range.mp h₂⟩ (by rw [← he, ← he]; exact h₃)
      exact congrArg Fin.val hh
    · rintro ⟨a, b⟩ hab
      obtain ⟨h₁, h₂⟩ := ha (a, b) hab
      simpa only [← he] using harc ⟨a, h₁⟩ ⟨b, h₂⟩ hab
    · rw [hb]; simp_rw [he]; rwa [sum_shift] at hk
  · rintro ⟨S, h, harc, hk⟩
    refine ⟨fun j => S j, oneProcessor_unit (fun a b hab => Fin.ext (h (mem_range.mpr a.isLt)
      (mem_range.mpr b.isLt) hab)), fun a b he => harc (a.val, b.val) he, ?_⟩
    rwa [sum_shift, ← hb]

private theorem well_formed_steps (i : Instance)
    (ha : ∀ e ∈ i.2.1, e.2 = e.1 + 1 ∧ e.2 < i.1.length) : WellFormed i := by
  have hb : ∀ a b : Job i, Relation.TransGen (Arc i) a b → a.val < b.val := by
    intro a b h
    induction h with
    | single h => have h' := (ha _ h).1; simp only at h'; omega
    | tail _ h ih =>
      have h' := (ha _ h).1
      simp only at h'; omega
  refine ⟨fun e h => by have := ha e h; omega, ?_, ?_, fun j h => (lt_irrefl _) (hb j j h)⟩
  · intro a h b g e
    exact Prod.ext e (by rw [(ha _ h).1, (ha _ g).1, e])
  · intro a h b g e
    exact Prod.ext (by have := ha _ h; have := ha _ g; omega) e

private def over (N : ℕ) (S : ℕ → ℕ) :=
  2 * (∑ j ∈ range N, (S j + 2)) - N * (N + 3)

private theorem over_spec (N : ℕ) (S : ℕ → ℕ) (hS : Set.InjOn S (range N)) :
    2 * (∑ j ∈ range N, (S j + 2)) = N * (N + 3) + over N S ∧
    ∀ j < N, S j < N + over N S := by
  let f := fun t : ℕ => N - 1 - t
  let r := range N
  have hsmall : ∑ j ∈ r, f (S j) ≤ ∑ j ∈ r, f j := by
    rw [← sum_image hS]
    calc
      _ ≤ ∑ t ∈ r ∪ r.image S, f t := sum_le_sum_of_subset subset_union_right
      _ = ∑ t ∈ r, f t := by
        symm
        refine sum_subset subset_union_left fun x _ hx => ?_
        unfold r at hx; unfold f; simp only [mem_range] at hx; omega
  have hbase : ∑ j ∈ r, (j + f j) = N * (N - 1) := by
    rw [sum_congr rfl (g := fun _ => N - 1) (fun j hj => by
      have : j < N := mem_range.mp hj; unfold f; omega)]
    simp [r]
  have hg : ∑ j ∈ r, (S j + f (S j)) = N * (N - 1) + ∑ j ∈ r, (S j - (N - 1)) := by
    rw [sum_congr rfl (g := fun j => (N - 1) + (S j - (N - 1))) (fun j _ => by
      unfold f; omega), sum_add_distrib]
    simp [r]
  rw [sum_add_distrib] at hbase hg
  have hid := sum_range_id_mul_two N
  have hl : N * (N + 3) = N * (N - 1) + N * 4 := by
    cases N with
    | zero => rfl
    | succ n => rw [Nat.succ_sub_one]; ring
  have hsum : N * (N + 3) + 2 * (∑ j ∈ r, (S j - (N - 1))) ≤
      2 * (∑ j ∈ range N, (S j + 2)) := by
    rw [sum_add_distrib (s := range N) (f := S), sum_const, card_range, smul_eq_mul]
    unfold r at *; omega
  refine ⟨by unfold over; omega, ?_⟩
  intro j hj
  have := single_le_sum (s := r) (f := fun k => S k - (N - 1)) (fun _ _ => Nat.zero_le _)
    (show j ∈ r from mem_range.mpr hj)
  unfold over; omega

private theorem fill (N : ℕ) (S : ℕ → ℕ) (hS : Set.InjOn S (range N))
    (hb : ∀ j < N, S j < N) (g : ℕ → ℕ) :
    ∑ j ∈ range N, g j = ∑ j ∈ range N, g (S j) := by
  have he : (range N).image S = range N := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr fun j hj => mem_range.mpr (hb j
      (mem_range.mp hj)))
    rw [card_image_of_injOn hS]
  rw [← sum_image hS, he]

private def lengthF (q B : ℕ) := (q + 1) * width q B + 2
private def total (q B : ℕ) := (q + 1) * period (width q B) + 2
private def ix (q B : ℕ) (as : List ℕ) (i : Fin as.length) (k : ℕ) :=
  lengthF q B + (pos q B as i + k)

private theorem width_ge (q B : ℕ) : 2 ≤ width q B := by
  have h := width_spec q B; unfold modulus at h; nlinarith

private theorem total_spec (q B : ℕ) (as : List ℕ) (hlen : as.length = 4 * (q + 1))
    (hsum : as.sum = (q + 1) * B) : total q B = lengthF q B + mass q B as := by
  rw [mass_eq q B as hlen hsum]; unfold total lengthF period; ring

private theorem base_ge (q N : ℕ) : high q + square q ≤ base q N := by
  have := Nat.mul_le_mul_right (high q + square q + 1) (Nat.le_add_left 1 N)
  unfold base; omega

private theorem reward_le (q N i : ℕ) (hi : i < q) : reward q i ≤ base q N := by
  have : square i ≤ square q := Nat.pow_le_pow_left (by omega) _
  unfold reward; have := base_ge q N; omega

private theorem toLag_len (q B : ℕ) (as : List ℕ) :
    (toLag q B as).1.length = lengthF q B + mass q B as := by
  have h := (bill_frame q (width q B) (base q (total q B)) (fun k => 2 * k) (width_ge _ _)
    (reward_le _ _) (by intros; omega)).1
  change (frameWeights q (width q B) (base q (total q B)) ++ _).length = _
  rw [List.length_append, h, item_lengths]; rfl

private theorem arcs_spec (q B : ℕ) (as : List ℕ) (e : ℕ × ℕ) :
    e ∈ (toLag q B as).2.1 ↔
      (∃ k, k + 1 < lengthF q B ∧ e = (k, k + 1)) ∨
      ∃ i : Fin as.length, ∃ k, k + 1 < size q B (as.get i) ∧
        e = (ix q B as i k, ix q B as i (k + 1)) := by
  change e ∈ arcsFrom 0 (chainMask (lengthF q B) ++ _) ↔ _
  rw [arcs_chain _ _ (by unfold lengthF; omega), arcs_items]
  simp [ix, Nat.add_assoc]

private theorem toLag_wf (q B : ℕ) (as : List ℕ) : WellFormed (toLag q B as) := by
  apply well_formed_steps
  intro e he
  rw [toLag_len]
  rcases (arcs_spec q B as e).mp he with ⟨k, hk, rfl⟩ | ⟨i, k, hk, rfl⟩
  · exact ⟨rfl, by simp only; omega⟩
  · have := pos_le q B as i
    exact ⟨rfl, by simp only [ix]; omega⟩

private theorem flat_spec (q B : ℕ) (as : List ℕ) (hlen : as.length = 4 * (q + 1))
    (hsum : as.sum = (q + 1) * B) : LagFeasible (toLag q B as) ↔
    ∃ S : ℕ → ℕ, Set.InjOn S (range (total q B)) ∧
      (∀ j, j + 1 < lengthF q B → S j + 2 ≤ S (j + 1)) ∧
      (∀ i k, k + 1 < size q B (as.get i) → S (ix q B as i k) + 2 ≤ S (ix q B as i (k + 1))) ∧
      bill (toLag q B as).1 S ≤ (toLag q B as).2.2 := by
  rw [lag_flat _ (toLag_wf q B as).1, toLag_len, ← total_spec _ _ _ hlen hsum]
  refine exists_congr fun S => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h, hK⟩
    exact ⟨fun j hj => h _ ((arcs_spec _ _ _ _).mpr (.inl ⟨j, hj, rfl⟩)),
      fun i k hk => h _ ((arcs_spec _ _ _ _).mpr (.inr ⟨i, k, hk, rfl⟩)), hK⟩
  · rintro ⟨hf, hi, hK⟩
    refine ⟨fun e he => ?_, hK⟩
    rcases (arcs_spec _ _ _ e).mp he with ⟨k, hk, rfl⟩ | ⟨i, k, hk, rfl⟩
    · exact hf k hk
    · exact hi i k hk

private theorem bill_spec (q B : ℕ) (as : List ℕ) (hlen : as.length = 4 * (q + 1))
    (hsum : as.sum = (q + 1) * B) (S : ℕ → ℕ) (hS : Set.InjOn S (range (total q B)))
    (hf : ∀ j, j + 1 < lengthF q B → S j + 2 ≤ S (j + 1))
    (hi : ∀ i k, k + 1 < size q B (as.get i) → S (ix q B as i k) + 2 ≤ S (ix q B as i (k + 1))) :
    bill (toLag q B as).1 S ≤ (toLag q B as).2.2 ↔
      base q (total q B) / 2 * over (total q B) S +
        high q * (∑ i : Fin as.length, slack (size q B (as.get i)) (S ∘ ix q B as i)) +
        ∑ i ∈ range q, reward q i ≤ ∑ i ∈ range q, reward q i * jump (width q B) S i := by
  let N := total q B
  let b := width q B
  let C := base q N
  have hN : 3 * q ≤ N * (N + 3) := by
    have hge : q + 1 ≤ N := by
      have h := Nat.mul_le_mul_left (q + 1) (show 1 ≤ period b by unfold period; omega)
      change q + 1 ≤ (q + 1) * period b + 2; omega
    nlinarith
  have hC : C = C / 2 * 2 := by unfold C base; omega
  have hc : high q + square q ≤ C / 2 := by
    have h := Nat.mul_le_mul_right (high q + square q + 1) (Nat.le_add_left 1 N)
    unfold C base; omega
  have hl : 3 * ∑ i ∈ range q, reward q i ≤ C / 2 * (N * (N + 3)) := by
    have h : ∑ i ∈ range q, reward q i ≤ ∑ _i ∈ range q, C / 2 := by
      apply sum_le_sum
      intro i h
      have : square i ≤ square q := Nat.pow_le_pow_left (by have := mem_range.mp h; omega) _
      unfold reward; omega
    rw [sum_const, card_range, smul_eq_mul] at h
    apply (Nat.mul_le_mul_left 3 h).trans
    rw [← Nat.mul_assoc, Nat.mul_comm (3 * q)]
    exact Nat.mul_le_mul_left _ hN
  have he : C * (∑ j ∈ range N, (S j + 2)) =
      C / 2 * (N * (N + 3)) + C / 2 * over N S := by
    conv_lhs => rw [hC, Nat.mul_assoc, (over_spec N S hS).1, Nat.mul_add]
  obtain ⟨hfl, hff⟩ := bill_frame q b C S (width_ge _ _) (reward_le q N) hf
  have hii := bill_items q B C as (fun k => S (lengthF q B + k)) (by omega) hi
  have hF : (q + 1) * b + 2 = lengthF q B := rfl
  rw [hF] at hfl hff
  have htot : N = lengthF q B + mass q B as := total_spec q B as hlen hsum
  have hcost : bill (toLag q B as).1 S + ∑ i ∈ range q, reward q i * (2 + jump b S i) =
      C / 2 * (N * (N + 3)) + C / 2 * over N S +
        (2 * high q * (mass q B as - as.length) +
          high q * (∑ i : Fin as.length, slack (size q B (as.get i)) (S ∘ ix q B as i))) := by
    change bill (frameWeights q b C ++ as.flatMap (itemWeights q B C)) S + _ = _
    rw [bill_append, hfl, add_right_comm, hff, hii, ← he]
    conv_rhs => lhs; rhs; rw [htot, sum_range_add]
    unfold ix; simp only [Function.comp_def]; ring
  have hrew : ∑ i ∈ range q, reward q i * (2 + jump b S i) =
      2 * ∑ i ∈ range q, reward q i + ∑ i ∈ range q, reward q i * jump b S i := by
    simp only [Nat.mul_add, sum_add_distrib, sum_mul, Nat.mul_comm 2]
  rw [hrew] at hcost
  change bill (toLag q B as).1 S ≤ C / 2 * (N * (N + 3)) +
    2 * high q * ((q + 1) * (b + 1) - as.length) - 3 * ∑ i ∈ range q, reward q i ↔
    C / 2 * over N S + _ + _ ≤ ∑ i ∈ range q, reward q i * jump b S i
  have hm : mass q B as = (q + 1) * (b + 1) := mass_eq q B as hlen hsum
  rw [← hm]; omega

private theorem placed_to_lag (q B : ℕ) (as : List ℕ) (hlen : as.length = 4 * (q + 1))
    (hsum : as.sum = (q + 1) * B)
    (s : Placed q (width q B) (fun i : Fin as.length => size q B (as.get i))) :
    WellFormed (toLag q B as) ∧ LagFeasible (toLag q B as) := by
  classical
  let b := width q B
  let L := lengthF q B
  let N := total q B
  have hb : 0 < b := lt_of_lt_of_le (by decide) (width_ge q B)
  have hN : N = L + mass q B as := total_spec q B as hlen hsum
  let R (t : ℕ) (i : Fin as.length) (k : ℕ) := k < size q B (as.get i) ∧ t = ix q B as i k
  have he (t : ℕ) : ∃ y : ℕ, (t < L → y = standard q b t) ∧
      ∀ i k, R t i k → y = s.T i + 2 * k := by
    by_cases h : ∃ i k, R t i k
    · obtain ⟨i, k, hk, rfl⟩ := h
      refine ⟨s.T i + 2 * k, fun ht => ?_, fun j m ⟨hm, e⟩ => ?_⟩
      · unfold ix at ht; unfold L at ht; omega
      · unfold ix at e
        rcases lt_trichotomy i j with h | rfl | h
        · have := pos_sep q B as i j h; omega
        · have : k = m := by omega
          rw [this]
        · have := pos_sep q B as j i h; omega
    · exact ⟨standard q b t, fun _ => rfl, fun i k h' => (h ⟨i, k, h'⟩).elim⟩
  choose S hF hI using he
  have ht (i k) (hk : k < size q B (as.get i)) : S (ix q B as i k) = s.T i + 2 * k :=
    hI _ i k ⟨hk, rfl⟩
  have cover (t : ℕ) (ht : t < N) : t < L ∨ ∃ i k, R t i k := by
    by_cases h : t < L
    · exact .inl h
    · obtain ⟨i, k, hk, e⟩ := pos_cover q B as (t - L) (by omega)
      exact .inr ⟨i, k, hk, by unfold ix; unfold L at *; omega⟩
  have hstd (i j : ℕ) (h : i < j) : standard q b i < standard q b j := by
    have := path_bound (j + 1) (standard q b) (fun k _ => standard_step q b k) i j h.le
      (by omega)
    omega
  have hij : Set.InjOn S (range N) := by
    intro t hu u hv e
    rcases cover t (mem_range.mp hu) with h | ⟨i, k, hk, rfl⟩ <;>
      rcases cover u (mem_range.mp hv) with g | ⟨j, m, hm, rfl⟩
    · rw [hF t h, hF u g] at e
      exact (show StrictMono (standard q b) from fun _ _ => hstd _ _).injective e
    · rw [hF t h, ht _ _ hm] at e; exact (s.apart _ _ hm _ h e.symm).elim
    · rw [hF u g, ht _ _ hk] at e; exact (s.apart _ _ hk _ g e).elim
    · rw [ht _ _ hk, ht _ _ hm] at e
      obtain rfl := s.inj _ _ hk _ _ hm e
      rw [show k = m by omega]
  have hbounded (t : ℕ) (ht' : t < N) : S t < N := by
    rcases cover t ht' with h | ⟨i, k, hk, rfl⟩
    · rw [hF t h]
      change t < (q + 1) * b + 2 at h
      change standard q b t < (q + 1) * period b + 2
      have hlast := standard_last q b hb
      rcases eq_or_lt_of_le (show t ≤ (q + 1) * b + 1 by omega) with e | h'
      · rw [e, hlast]; omega
      · have := hstd _ _ h'; omega
    · rw [ht i k hk]; exact s.item i k hk
  have hf (j) (hj : j + 1 < L) : S j + 2 ≤ S (j + 1) := by
    rw [hF _ hj, hF _ (by omega)]; exact standard_step _ _ _
  have hi (i k) (hk : k + 1 < size q B (as.get i)) :
      S (ix q B as i k) + 2 ≤ S (ix q B as i (k + 1)) := by
    rw [ht _ _ hk, ht _ _ (by omega)]; omega
  refine ⟨toLag_wf _ _ _, (flat_spec q B as hlen hsum).mpr ⟨S, hij, hf, hi,
    (bill_spec q B as hlen hsum S hij hf hi).mpr ?_⟩⟩
  have he0 : over N S = 0 := by
    unfold over
    rw [← fill N S hij hbounded (fun t => t + 2), sum_add_distrib, sum_const,
      card_range, smul_eq_mul]
    have := sum_range_id_mul_two N
    have h : N * (N + 3) = N * (N - 1) + N * 4 := by
      cases N with | zero => rfl | succ n => rw [Nat.succ_sub_one]; ring
    omega
  have hx (i : Fin as.length) (_ : i ∈ univ) :
      slack (size q B (as.get i)) (S ∘ ix q B as i) = 0 := by
    have := size_pos q B (as.get i)
    simp only [slack, Function.comp_apply]
    rw [ht _ _ (by omega), ht _ _ (by omega)]; omega
  have h1 (i : ℕ) (h : i ∈ range q) : jump (width q B) S i = 1 := by
    have hle := Nat.mul_le_mul_right (width q B) (show i + 1 ≤ q + 1 by
      have := mem_range.mp h; omega)
    have h' : (i + 1) * width q B + 1 < L := by unfold L lengthF; omega
    unfold jump; rw [hF _ h', hF _ (by omega)]
    exact standard_jump q b hb _ (mem_range.mp h)
  change over (total q B) S = 0 at he0
  rw [he0, sum_eq_zero hx, Nat.mul_zero, Nat.mul_zero, zero_add, zero_add]
  exact le_of_eq (sum_congr rfl (fun i h => by rw [h1 i h, mul_one]))

private theorem bins_to_lag (q B : ℕ) (as : List ℕ) (hlen : as.length = 4 * (q + 1))
    (hsum : as.sum = (q + 1) * B) (hbin : ExactFourBin (q + 1) B as) :
    WellFormed (toLag q B as) ∧ LagFeasible (toLag q B as) := by
  obtain ⟨s⟩ := place_bins q B as hbin
  exact placed_to_lag q B as hlen hsum s

private theorem lag_to_timetable (q B : ℕ) (as : List ℕ) (hlen : as.length = 4 * (q + 1))
    (hsum : as.sum = (q + 1) * B) (hs : LagFeasible (toLag q B as)) :
    Nonempty (Timetable q (width q B) (fun i : Fin as.length => size q B (as.get i))) := by
  obtain ⟨S, hi, hf, hg, hk⟩ := (flat_spec q B as hlen hsum).mp hs
  have hN := total_spec q B as hlen hsum
  have h₁ (j : ℕ) (hj : j < lengthF q B) : j < total q B := by omega
  have h₂ (i : Fin as.length) (k : ℕ) (hk : k < size q B (as.get i)) :
      ix q B as i k < total q B := by
    have := pos_le q B as i; unfold ix; omega
  have h := (over_spec _ _ hi).2
  refine ⟨⟨S, fun i => S ∘ ix q B as i, over (total q B) S, hf, hg,
    fun j hj => h j (h₁ j hj), fun i k hh => h _ (h₂ i k hh), ?_, ?_,
    (bill_spec q B as hlen hsum S hi hf hg).mp hk⟩⟩
  · intro i k hk j hj he
    have heq := hi (mem_range.mpr (h₂ i k hk)) (mem_range.mpr (h₁ j hj)) he
    change j < lengthF q B at hj
    unfold ix at heq; omega
  · intro he g
    have hb (j : ℕ) (hj : j < total q B) : S j < total q B := by
      have := h j hj; omega
    change ∑ j ∈ range (total q B), g j = _
    rw [fill _ _ hi hb g, hN, sum_range_add, sum_mass]
    rfl

private theorem lag_iff_bins (q B : ℕ) (as : List ℕ) (hlen : as.length = 4 * (q + 1))
    (hsum : as.sum = (q + 1) * B) :
    WellFormed (toLag q B as) ∧ LagFeasible (toLag q B as) ↔ ExactFourBin (q + 1) B as := by
  refine ⟨fun h => ?_, bins_to_lag q B as hlen hsum⟩
  obtain ⟨t⟩ := lag_to_timetable q B as hlen hsum h.2
  have hb : 0 < width q B := by
    have h := width_spec q B; unfold modulus at h; nlinarith
  obtain ⟨s⟩ := timetable_packed hb t
  exact packed_to_bins q B as hlen hsum s

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
  (colorItems colorTriples binTarget fourBinItems_length_and_pos colorToMPM_feasible_iff
    toMPM_feasible_iff)
open Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private def bins (n m : ℕ) := (9 * n + 3) * m
private def target (n m : ℕ) := binTarget ((4 * n + 1) * m)
private def ofGraph (n : ℕ) (es : List (ℕ × ℕ)) :=
  toLag (bins n es.length - 1) (target n es.length) (colorItems n es)

-- Mirrors the private length_colorTriples in MPM's Internal.ColorToFourBin.
private theorem triples_count (n : ℕ) (es : List (ℕ × ℕ)) :
    (colorTriples n es).length = bins n es.length := by
  open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal in
    simp [colorTriples, freeTriples, passTriples, absorbTriples, portTriples, bins,
      List.length_flatMap]
  ring

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
  (dummyRank freeTriples passTriples absorbTriples portTriples fourBinItems_sum)

private def three (f : ℕ → ℕ) (k : ℕ) := f k + f (k + 1) + f (k + 2)
private def rank (u v j : ℕ) := if j = u then 0 else if j = v then 1 else 2 + dummyRank u v j

private theorem rank_perm (n u v : ℕ) (hu : u < n) (hv : v < n) (hne : u ≠ v) (f : ℕ → ℕ) :
    (∑ j ∈ range n, f (rank u v j)) = ∑ j ∈ range n, f j := by
  have hinj : Set.InjOn (rank u v) (range n) := by
    intro i _ j _ h
    unfold rank dummyRank at h
    split_ifs at h <;> omega
  have hsub : (range n).image (rank u v) ⊆ range n := by
    refine image_subset_iff.mpr fun j hj => mem_range.mpr ?_
    have := mem_range.mp hj
    unfold rank dummyRank; split_ifs <;> omega
  rw [← sum_image hinj, eq_of_subset_of_card_le hsub (card_image_of_injOn hinj).ge]

private def ports (f g : ℕ → ℕ) (o j : ℕ) : ℕ :=
  if j < 2 then 3 * f (o + j) + three g o else 3 * (f (o + 1 + j) + g (o + 1 + j))

private theorem ports_sum (f g : ℕ → ℕ) (o n u v : ℕ) (hn : 3 ≤ n)
    (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    3 * f (o + 2) + three g o + ∑ j ∈ range n, ports f g o (rank u v j) =
      3 * ∑ j ∈ range (n + 1), (f (o + j) + g (o + j)) := by
  rw [rank_perm _ _ _ hu hv hne]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  rw [show 2 + k + 1 = 3 + k by omega, sum_range_add _ 2 k, sum_range_add _ 3 k]
  have h (i : ℕ) : ports f g o (2 + i) = 3 * (f (o + (3 + i)) + g (o + (3 + i))) := by
    simp [ports, show ¬ 2 + i < 2 by omega, show o + 1 + (2 + i) = o + (3 + i) by omega]
  simp only [h, ← mul_sum, sum_range_succ, range_zero, sum_empty, zero_add, add_zero]
  simp [ports, three]; ring

private def readPort (o t u v w c : ℕ) : ℕ × ℕ × ℕ :=
  if w = u then (o, o + c, t + c)
  else if w = v then (o + 1, o + c, t + c)
  else (o + 3 + dummyRank u v w, o + 3 + dummyRank u v w, t + c)

private def score (f g h : ℕ → ℕ) (t : ℕ × ℕ × ℕ) := f t.1 + g t.2.1 + h t.2.2

private theorem score_port (f g h : ℕ → ℕ) (o t u v w : ℕ) :
    score f g h (readPort o t u v w 0) + score f g h (readPort o t u v w 1) +
      score f g h (readPort o t u v w 2) = ports f g o (rank u v w) + three h t := by
  unfold readPort rank
  split_ifs <;> simp [score, ports, three, show ¬2 + dummyRank u v w < 2 by omega,
    show o + 1 + (2 + dummyRank u v w) = o + 3 + dummyRank u v w by omega] <;> ring

private theorem sum_blocks (a b : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range a, ∑ k ∈ range b, f (j * b + k)) = ∑ t ∈ range (a * b), f t := by
  induction a with
  | zero => simp
  | succ a ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

private theorem sum_grid (n m : ℕ) (f : ℕ → ℕ) :
    (∑ e ∈ range m, ∑ v ∈ range n, three f (3 * (e * n + v))) =
      ∑ t ∈ range (3 * n * m), f t := by
  rw [sum_blocks m n (fun k => three f (3 * k)), show 3 * n * m = m * n * 3 by ring,
    ← sum_blocks (m * n) 3 f]
  apply sum_congr rfl; intro i _
  simp [three, sum_range_succ, Nat.mul_comm i 3]

private theorem sum_rotate (m : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range m, f ((i + 1) % m)) = ∑ i ∈ range m, f i := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ, Nat.mod_self]
    conv_rhs => rw [sum_range_succ']
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.mod_eq_of_lt (by have := mem_range.mp hi; omega)]

private theorem sum_list (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih, sum_range_succ]

private theorem sum_rows {α : Type} (n m : ℕ) (r : ℕ → ℕ → α) (f : α → ℕ) :
    (((List.range n).flatMap (fun j => (List.range m).map (r j))).map f).sum =
      ∑ e ∈ range m, ∑ j ∈ range n, f (r j e) := by
  rw [sum_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.sum_append, ih, List.map_map, sum_list, sum_range_succ]; rfl

private def band (n m e : ℕ) := 3 * n * m + e * (n + 1)
private def tripleTotal (f : ℕ → ℕ) (n m : ℕ) :=
  2 * (∑ j ∈ range (3 * n * m), f j) +
    3 * (∑ j ∈ range (m * (n + 1)), f (3 * n * m + j))

private def grid (n e v : ℕ) := 3 * (e * n + v)
private def fg (f g h : ℕ → ℕ) (j : ℕ) := f j + g j + h j
private def edgeScore (f g h : ℕ → ℕ) (n m e u v : ℕ) :=
  let o := band n m e
  let s := score f g h
  let free := fun c => s (o + 2, o + c, o + n)
  let pass := fun w c => s (grid n e w + c, grid n e w + c, o + w)
  let ab := fun w c => s (grid n e w + c, grid n ((e + 1) % m) w + c, grid n e w + c)
  let pt := fun w c => s (readPort o (grid n e w) u v w c)
  free 0 + free 1 + free 2 +
    (∑ w ∈ range n, (pass w 0 + pass w 1 + pass w 2)) +
    (∑ w ∈ range n, (ab w 0 + ab w 1 + ab w 2)) +
    ∑ w ∈ range n, (pt w 0 + pt w 1 + pt w 2)

private theorem edge_score (f g h : ℕ → ℕ) (n m e u v : ℕ) (hn : 3 ≤ n) (hu : u < n)
    (hv : v < n) (hne : u ≠ v) :
    edgeScore f g h n m e u v =
      2 * (∑ w ∈ range n, three f (grid n e w)) + (∑ w ∈ range n, three g (grid n e w)) +
      (∑ w ∈ range n, three g (grid n ((e + 1) % m) w)) +
      2 * (∑ w ∈ range n, three h (grid n e w)) +
      3 * (∑ j ∈ range (n + 1), fg f g h (band n m e + j)) := by
  let o := band n m e
  have hp := ports_sum f g o n u v hn hu hv hne
  have hh : (∑ j ∈ range (n + 1), fg f g h (band n m e + j)) =
      (∑ j ∈ range (n + 1), (f (o + j) + g (o + j))) +
        ((∑ j ∈ range n, h (o + j)) + h (o + n)) := by
    unfold fg; rw [sum_add_distrib, sum_range_succ (fun j => h (band n m e + j))]
  rw [hh, Nat.mul_add 3, ← hp]
  unfold edgeScore
  simp only [score_port]
  simp only [score, three, sum_add_distrib, add_zero, o]
  ring

private theorem total_score (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (f g h : ℕ → ℕ) :
    ((colorTriples n es).map (score f g h)).sum = tripleTotal (fg f g h) n es.length := by
  let m := es.length
  have ha : ((colorTriples n es).map (score f g h)).sum =
      ∑ e ∈ range m, edgeScore f g h n m e (es.getD e (0, 0)).1 (es.getD e (0, 0)).2 := by
    simp only [colorTriples, List.map_append, List.sum_append, passTriples, absorbTriples,
      portTriples, freeTriples, sum_rows, List.map_map, sum_list, Function.comp_def,
      edgeScore, sum_add_distrib, readPort, band, grid, m]
  rw [ha]
  have hs (e : ℕ) (he' : e ∈ range m) := by
    have hi : e < es.length := mem_range.mp he'
    have h₁ : es.getD e (0, 0) ∈ es := by simp [List.getD, hi]
    exact edge_score f g h n m e _ _ hn (he _ h₁).1 (he _ h₁).2.1 (he _ h₁).2.2
  rw [sum_congr rfl hs]
  have hcol : (∑ e ∈ range m, ∑ j ∈ range (n + 1), fg f g h (band n m e + j)) =
      ∑ j ∈ range (m * (n + 1)), fg f g h (3 * n * m + j) := by
    simpa only [band, Nat.add_assoc] using sum_blocks m (n + 1) (fun k => fg f g h (3 * n * m + k))
  simp only [sum_add_distrib, ← mul_sum]
  rw [hcol, sum_rotate m (fun e => ∑ w ∈ range n, three g (grid n e w))]
  unfold grid
  rw [sum_grid, sum_grid, sum_grid]
  unfold tripleTotal fg m; simp only [sum_add_distrib]; ring

private def hits (i x : ℕ) := if x = i then 1 else 0

private theorem hits_sum {α : Type} (ts : List α) (p : α → ℕ) (i : ℕ) :
    (ts.filter (fun t => decide (p t = i))).length = (ts.map fun t => hits i (p t)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => by_cases e : p t = i <;> simp [hits, e, ih, Nat.add_comm]

private theorem hits_total (n m i : ℕ) :
    tripleTotal (hits i) n m =
      if i < (4 * n + 1) * m then if i < 3 * n * m then 2 else 3 else 0 := by
  have H (a : ℕ) : ∑ k ∈ range a, hits i k = if i < a then 1 else 0 := by simp [hits]
  have he : (4 * n + 1) * m = 3 * n * m + m * (n + 1) := by ring
  have h := H ((4 * n + 1) * m)
  rw [he, sum_range_add, H] at h
  unfold tripleTotal; rw [H, he]
  split_ifs at * <;> omega

private theorem projections (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (i : ℕ) :
    let ts := colorTriples n es
    let d := if i < (4 * n + 1) * es.length then if i < 3 * n * es.length then 2 else 3 else 0
    (ts.filter (fun t => decide (t.1 = i))).length = d ∧
    (ts.filter (fun t => decide (t.2.1 = i))).length = d ∧
    (ts.filter (fun t => decide (t.2.2 = i))).length = d := by
  dsimp only
  rw [hits_sum _ Prod.fst, hits_sum (colorTriples n es) (fun t => t.2.1) i,
    hits_sum (colorTriples n es) (fun t => t.2.2) i]
  have hx := total_score n es hn he (hits i) (fun _ => 0) (fun _ => 0)
  have hy := total_score n es hn he (fun _ => 0) (hits i) (fun _ => 0)
  have hz := total_score n es hn he (fun _ => 0) (fun _ => 0) (hits i)
  unfold score fg at hx hy hz
  simp only [add_zero, zero_add, hits_total] at hx hy hz
  exact ⟨hx, hy, hz⟩

private theorem items_sum_aux (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2)
    (hlen : (colorTriples n es).length = (9 * n + 3) * es.length) :
    (colorItems n es).sum = (9 * n + 3) * es.length * binTarget ((4 * n + 1) * es.length) := by
  let q := (4 * n + 1) * es.length
  let t := colorTriples n es
  have H (i : ℕ) := projections n es hn he i
  have lim (a : ℕ × ℕ × ℕ) (ha : a ∈ t) (p : ℕ × ℕ × ℕ → ℕ)
      (hc : ∀ i, q ≤ i → (t.filter (fun z => decide (p z = i))).length = 0) : p a < q := by
    by_contra! hg
    have h := List.eq_nil_of_length_eq_zero (hc (p a) hg)
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨ha, decide_eq_true rfl⟩) h
  have hb (a : ℕ × ℕ × ℕ) (ha : a ∈ t) : a.1 < q ∧ a.2.1 < q ∧ a.2.2 < q := by
    refine ⟨lim a ha Prod.fst ?_, lim a ha (fun x => x.2.1) ?_, lim a ha (fun x => x.2.2) ?_⟩
    · intro i hi; exact (H i).1.trans (ite_eq_right (not_lt.mpr hi))
    · intro i hi; exact (H i).2.1.trans (ite_eq_right (not_lt.mpr hi))
    · intro i hi; exact (H i).2.2.trans (ite_eq_right (not_lt.mpr hi))
  rw [← hlen]
  refine fourBinItems_sum q (3 * n * es.length) t (by unfold q; nlinarith)
    (by unfold q; nlinarith) ?_ hb ?_ ?_ ?_
  · unfold t q; rw [hlen]; exact Nat.eq_sub_of_add_eq (by ring)
  · exact fun i hi => (H i).1.trans (ite_eq_left hi)
  · exact fun i hi => (H i).2.1.trans (ite_eq_left hi)
  · exact fun i hi => (H i).2.2.trans (ite_eq_left hi)

private theorem items_sum (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (colorItems n es).sum = bins n es.length * target n es.length := by
  exact items_sum_aux n es hn hm he (triples_count n es)

private theorem graph_spec (n : ℕ) (es : List (ℕ × ℕ)) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (edgeGraph n es).Colorable 3 ↔ WellFormed (ofGraph n es) ∧ LagFeasible (ofGraph n es) := by
  let m := es.length
  have hp : 1 ≤ bins n es.length := by unfold bins; nlinarith
  have hlen := fourBinItems_length_and_pos ((4 * n + 1) * m) (3 * n * m) (colorTriples n es)
    (by unfold m; nlinarith) (by nlinarith)
    (by rw [triples_count]; unfold bins m; exact Nat.eq_sub_of_add_eq (by ring))
  rw [triples_count] at hlen
  have hsum := items_sum n es hn hm he
  have hred := (colorToMPM_feasible_iff n es hn hm he).trans
    (toMPM_feasible_iff _ _ _ hp hlen.1 hlen.2 hsum)
  unfold ofGraph
  rw [lag_iff_bins _ _ _ (by rw [Nat.sub_add_cancel hp]; exact hlen.1)
    (by rw [Nat.sub_add_cancel hp]; exact hsum), Nat.sub_add_cancel hp]
  exact hred

-- Mirrors the private reduceCol_good in MPM's Hardness.
private theorem colour_input (x : List Bool) :
    ∃ n es, reduceCol x = encodeE n es ∧ 3 ≤ n ∧ 1 ≤ es.length ∧
      ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := by
  unfold reduceCol
  split
  · rename_i φ _
    have hg := colGood_colSt φ
    refine ⟨_, _, rfl, hg.three_le, List.length_pos_iff.mpr ?_, fun e h =>
      hg.em_lt e (List.mem_reverse.mp h)⟩
    exact List.ne_nil_of_mem (List.mem_reverse.mpr hg.palette.1)
  · refine ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], rfl, ?_⟩
    decide

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open Computability Cslib.Complexity.PolynomialEncoding Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool
private abbrev unary (n : ℕ) := List.replicate n false
private def Emits {α : Type} (x f : α → Bits) :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ a, g (x a) = f a
private def Count {α : Type} (x : α → Bits) (m : α → ℕ) := Emits x (fun a => unary (m a))
private def extend {α : Type} (x : α → Bits) (z : α × ℕ) := delimit (unary z.2) ++ x z.1

section
variable {α β : Type} {x : α → Bits} {y : β → Bits} {f g : α → Bits} {m n : α → ℕ}
private theorem Emits.of_eq (hf : Emits x f) (h : ∀ a, f a = g a) : Emits x g :=
  funext h ▸ hf
private theorem Count.of_eq (hm : Count x m) (h : ∀ a, m a = n a) : Count x n :=
  funext h ▸ hm
private theorem Emits.const (s : Bits) : Emits x (fun _ => s) := ⟨_, polyConst s, fun _ => rfl⟩
private theorem Count.const (k : ℕ) : Count x (fun _ => k) := Emits.const _
private theorem Emits.post (hf : Emits x f) {h : Bits → Bits} (hh : IsPolyTime h) :
    Emits x (fun a => h (f a)) := by
  obtain ⟨r, hr, he⟩ := hf
  exact ⟨_, hr.comp hh, fun a => congrArg h (he a)⟩
private theorem Emits.reindex (hf : Emits x f) (p : β → α) (hp : Emits y (fun z => x (p z))) :
    Emits y (fun z => f (p z)) := by
  obtain ⟨r, hr, he⟩ := hf
  exact (hp.post hr).of_eq (fun z => he (p z))
private theorem Count.reindex (hf : Count x m) (p : β → α) (hp : Emits y (fun z => x (p z))) :
    Count y (fun z => m (p z)) := Emits.reindex hf p hp
private theorem Emits.id (x : α → Bits) : Emits x x := by
  exact ⟨fun s => s, ⟨Turing.idComputableInPolyTime _⟩, fun _ => rfl⟩
private theorem Emits.context (x : α → Bits) : Emits (extend x) (fun z => x z.1) :=
  ⟨_, polyAfterFrame, fun _ => afterFrame_delimit _ _⟩
private theorem Count.index (x : α → Bits) : Count (extend x) Prod.snd :=
  ⟨_, polyFirstFrame, fun _ => firstFrame_delimit _ _⟩
private theorem Count.lift (hm : Count x m) : Count (extend x) (fun z => m z.1) :=
  hm.reindex Prod.fst (Emits.context x)
private theorem Emits.append (hf : Emits x f) (hg : Emits x g) :
    Emits x (fun a => f a ++ g a) := by
  obtain ⟨u, hu, h₁⟩ := hf
  obtain ⟨v, hv, h₂⟩ := hg
  exact ⟨_, polyAppend hu hv, fun a => congrArg₂ (· ++ ·) (h₁ a) (h₂ a)⟩
private theorem Count.add (hm : Count x m) (hn : Count x n) :
    Count x (fun a => m a + n a) :=
  (Emits.append hm hn).of_eq (fun _ => by unfold unary; rw [List.replicate_add])
private theorem Count.bin (hm : Count x m) : Emits x (fun a => encodeNat (m a)) :=
  (Emits.post hm isPolyTime_unaryToBin).of_eq (fun _ => by simp [unary])
private theorem Count.rep (hm : Count x m) (hf : Emits x f) :
    Emits x (fun a => (List.replicate (m a) (f a)).flatten) := by
  obtain ⟨u, hu, h₁⟩ := hm
  obtain ⟨v, hv, h₂⟩ := hf
  exact ⟨_, polyRepeatBlock hu hv, fun a => by simp [h₁, h₂, unary]⟩
private theorem Count.mul (hm : Count x m) (hn : Count x n) :
    Count x (fun a => m a * n a) :=
  (hm.rep hn).of_eq (fun _ => List.flatten_replicate_replicate)
private theorem Count.pow (hm : Count x m) (k : ℕ) : Count x (fun a => (m a) ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact Count.const _
  | succ k ih => simp only [pow_succ]; exact ih.mul hm
private theorem Emits.iteLt (hm : Count x m) (hn : Count x n) (hf : Emits x f) (hg : Emits x g) :
    Emits x (fun a => if m a < n a then f a else g a) := by
  obtain ⟨u, hu, h₁⟩ := hm.bin
  obtain ⟨v, hv, h₂⟩ := hn.bin
  obtain ⟨r, hr, h₃⟩ := hf
  obtain ⟨s, hs, h₄⟩ := hg
  exact ⟨_, polyIte (polyNatLt hu hv) hr hs, fun a => by simp [h₁, h₂, h₃, h₄]⟩
private theorem Count.iteLt {r s : α → ℕ} (hm : Count x m) (hn : Count x n)
    (hr : Count x r) (hs : Count x s) : Count x (fun a => if m a < n a then r a else s a) :=
  (Emits.iteLt hm hn hr hs).of_eq (fun _ => by dsimp only; split <;> rfl)
private theorem Count.iteEq {r s : α → ℕ} (hm : Count x m) (hn : Count x n)
    (hr : Count x r) (hs : Count x s) : Count x (fun a => if m a = n a then r a else s a) :=
  (hm.iteLt hn hs (hn.iteLt hm hs hr)).of_eq (fun _ => by split_ifs <;> omega)
private theorem Emits.loop (hm : Count x m) {h : α → ℕ → Bits}
    (hh : Emits (extend x) (fun z => h z.1 z.2)) :
    Emits x (fun a => (List.range (m a)).flatMap (h a)) := by
  obtain ⟨u, hu, he⟩ := hm
  obtain ⟨g, hg, hr⟩ := hh
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime _⟩
  have ht := polyTabulate hu hid (f := fun i c => g (delimit i ++ c))
    ((polyPack polyFirstFrame polyAfterFrame).comp hg)
  refine ⟨_, ht, fun a => ?_⟩
  simp only [he, unary, List.length_replicate]
  exact List.flatMap_congr fun i _ => hr (a, i)
private theorem Count.sub (hm : Count x m) (hn : Count x n) : Count x (fun a => m a - n a) := by
  have hd (m n : ℕ) : (List.range m).flatMap (fun i => if i < n then [] else [false]) =
      unary (m - n) := by
    induction m with
    | zero => simp [unary]
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
      split
      · rename_i h; rw [show m + 1 - n = m - n by omega, List.append_nil]
      · rename_i h; rw [show m + 1 - n = m - n + 1 by omega]
        unfold unary; rw [List.replicate_add]; rfl
  exact (Emits.loop hm (h := fun a i => if i < n a then [] else [false])
    (Emits.iteLt (Count.index x) hn.lift (Emits.const []) (Emits.const [false]))).of_eq
    (fun a => hd (m a) (n a))
private theorem Count.sum (hm : Count x m) {h : α → ℕ → ℕ}
    (hh : Count (extend x) (fun z => h z.1 z.2)) :
    Count x (fun a => ∑ i ∈ Finset.range (m a), h a i) := by
  refine (Emits.loop hm (h := fun a i => unary (h a i)) hh).of_eq fun a => ?_
  dsimp only
  induction m a with
  | zero => simp [unary]
  | succ k ih => rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton,
      Finset.sum_range_succ]; exact by unfold unary; rw [List.replicate_add]
end

private def frameNums (u : Bits) : Bits :=
  scan (fun () b => ((), if b then [true, false] else [false])) (fun _ => []) () u

private theorem frameNums_step (n : ℕ) (r : Bits) :
    frameNums (List.replicate n true ++ false :: r) = delimit (unary n) ++ frameNums r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold frameNums at ih ⊢; simp [List.replicate_succ, scan, ih, unary, delimit]

private def endpoints (es : List (ℕ × ℕ)) := es.flatMap (fun e => [unary e.1, unary e.2])
private theorem frameNums_spec (n : ℕ) (es : List (ℕ × ℕ)) :
    frameNums (encodeE n es) = ((unary n :: endpoints es).map delimit).flatten := by
  change frameNums (List.replicate n true ++ false :: edgeBits es) = _
  rw [frameNums_step, List.map_cons, List.flatten_cons]
  apply congrArg (delimit (unary n) ++ ·)
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : edgeBits (e :: es) = List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ false :: edgeBits es) := by simp [edgeBits]
    rw [he, frameNums_step, frameNums_step, ih]; rfl

private def edgeCount : Bits → Bits :=
  scan (fun s b => if b then (s, []) else if s then (false, [false]) else (true, []))
    (fun _ => []) false
private theorem edgeCount_spec (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeCount (encodeE n es) = unary es.length := by
  let p : Bool → Bool → Bool × Bits := fun s b =>
    if b then (s, []) else if s then (false, [false]) else (true, [])
  have hr (s : Bool) (k : ℕ) (r : Bits) :
      scan p (fun _ => []) s (List.replicate k true ++ false :: r) =
        (if s then [false] else []) ++ scan p (fun _ => []) (!s) r := by
    induction k with
    | zero => cases s <;> rfl
    | succ k ih => simpa [List.replicate_succ, scan, p] using ih
  change scan p (fun _ => []) false (List.replicate n true ++ false :: edgeBits es) = _
  rw [hr]; change scan p (fun _ => []) true (edgeBits es) = _
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : edgeBits (e :: es) = List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ false :: edgeBits es) := by simp [edgeBits]
    rw [he, hr, hr]; simpa [unary, List.replicate_succ] using ih

private theorem endpoint_spec (es : List (ℕ × ℕ)) (i : ℕ) :
    (endpoints es).getD (2 * i) [] = unary (es.getD i (0, 0)).1 ∧
    (endpoints es).getD (2 * i + 1) [] = unary (es.getD i (0, 0)).2 := by
  induction es generalizing i with
  | nil => simp [endpoints, unary]
  | cons e es ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i => rw [Nat.mul_succ]; exact ih i

section
variable {α : Type} {x : α → Bits} {n : α → ℕ} {es : α → List (ℕ × ℕ)}
private theorem num_at (he : Emits x (fun a => encodeE (n a) (es a))) {k : α → ℕ}
    (hk : Count x k) : Emits x (fun a => (unary (n a) :: endpoints (es a)).getD (k a) []) := by
  obtain ⟨g, hg, hg'⟩ := he
  obtain ⟨u, hu, hu'⟩ := hk.bin
  have hx : IsPolyTime frameNums := polyScan _ _ _
  refine ⟨_, polyFrameAt hu (hg.comp hx), fun a => ?_⟩
  simp only [frameAt, hu', Function.comp_apply, hg', frameNums_spec,
    undelimitBlocks_flatten_delimit]
  simp

private theorem vertex_count (he : Emits x (fun a => encodeE (n a) (es a))) : Count x n :=
  num_at he (Count.const 0)
private theorem edge_count (he : Emits x (fun a => encodeE (n a) (es a))) :
    Count x (fun a => (es a).length) :=
  (he.post (show IsPolyTime edgeCount from polyScan _ _ _)).of_eq (fun _ => edgeCount_spec _ _)
private theorem left_edge (he : Emits x (fun a => encodeE (n a) (es a))) {i : α → ℕ}
    (hi : Count x i) : Count x (fun a => ((es a).getD (i a) (0, 0)).1) :=
  (num_at he (((Count.const 2).mul hi).add (Count.const 1))).of_eq
    (fun _ => (endpoint_spec _ _).1)
private theorem right_edge (he : Emits x (fun a => encodeE (n a) (es a))) {i : α → ℕ}
    (hi : Count x i) : Count x (fun a => ((es a).getD (i a) (0, 0)).2) :=
  (num_at he ((((Count.const 2).mul hi).add (Count.const 1)).add (Count.const 1))).of_eq
    (fun _ => (endpoint_spec _ _).2)
end

private abbrev EdgeList := List (ℕ × ℕ)
private abbrev Block := ℕ → EdgeList → ℕ → Bits
private def ComputesBlock (g : Block) := ∀ {α : Type} {x : α → Bits} {n : α → ℕ}
    {es : α → EdgeList} {i : α → ℕ}, Emits x (fun a => encodeE (n a) (es a)) → Count x i →
    Emits x (fun a => g (n a) (es a) (i a))
private def Runs (g : Block) (l : ℕ → EdgeList → List ℕ) :=
  ∀ ⦃α : Type⦄ ⦃x : α → Bits⦄ ⦃n : α → ℕ⦄ ⦃es : α → EdgeList⦄,
    Emits x (fun a => encodeE (n a) (es a)) →
    Emits x (fun a => (l (n a) (es a)).flatMap (g (n a) (es a)))

private theorem Runs.append {g : Block} {l r : ℕ → EdgeList → List ℕ} (hl : Runs g l)
    (hr : Runs g r) : Runs g (fun n es => l n es ++ r n es) := by
  intro α x n es he
  exact ((hl he).append (hr he)).of_eq (fun _ => List.flatMap_append.symm)

section
variable {α : Type} {x : α → Bits} {n : α → ℕ} {es : α → EdgeList}
private theorem Emits.lift (h : Emits x (fun a => encodeE (n a) (es a))) :
    Emits (extend x) (fun z => encodeE (n z.1) (es z.1)) :=
  h.reindex Prod.fst (Emits.context x)
private theorem Count.val {q a b c d e : α → ℕ} (hq : Count x q) (ha : Count x a)
    (hb : Count x b) (hc : Count x c) (hd : Count x d) (he : Count x e) :
    Count x (fun z => binVal (q z) (a z) (b z) (c z) (d z) (e z)) := by
  let u := (Count.const 4).mul hq
  exact ((((ha.mul ((Count.const 9).mul (u.pow 3))).add
    (hb.mul ((Count.const 9).mul (u.pow 2)))).add
    (hc.mul ((Count.const 9).mul u))).add (hd.mul (Count.const 9))).add he
private theorem count_q (h : Emits x (fun a => encodeE (n a) (es a))) :
    Count x (fun a => (4 * n a + 1) * (es a).length) :=
  (((Count.const 4).mul (vertex_count h)).add (Count.const 1)).mul (edge_count h)
private theorem count_cut (h : Emits x (fun a => encodeE (n a) (es a))) :
    Count x (fun a => 3 * n a * (es a).length) :=
  ((Count.const 3).mul (vertex_count h)).mul (edge_count h)
private theorem count_grid (h : Emits x (fun a => encodeE (n a) (es a)))
    {v i : α → ℕ} (hv : Count x v) (hi : Count x i) (c : ℕ) :
    Count x (fun a => 3 * (i a * n a + v a) + c) :=
  ((Count.const 3).mul ((hi.mul (vertex_count h)).add hv)).add (Count.const c)
private theorem count_off (h : Emits x (fun a => encodeE (n a) (es a)))
    {i : α → ℕ} (hi : Count x i) :
    Count x (fun a => 3 * n a * (es a).length + i a * (n a + 1)) :=
  (count_cut h).add (hi.mul ((vertex_count h).add (Count.const 1)))
end

private def XYZ (a b c d r s q cut : ℕ) : List ℕ := (List.range q).flatMap fun i =>
  let v := fun j => binVal q a (b * (q - 1 - i)) (c * (q - 1 - i)) (d * (q - 1 - i)) j
  if i < cut then [v r, v s] else [v r, v s, v s]

private theorem runs_xyz {g : Block} (hg : ComputesBlock g) (a b c d r s : ℕ) :
    Runs g (fun n es => XYZ a b c d r s ((4 * n + 1) * es.length) (3 * n * es.length)) := by
  intro α x n es he
  unfold XYZ
  simp only [List.flatMap_assoc]
  apply Emits.loop (count_q he)
  have h := he.lift
  have hq := count_q h
  have i := Count.index x
  have t := (hq.sub (Count.const 1)).sub i
  have f (k : ℕ) := hg h (hq.val (Count.const a) ((Count.const b).mul t)
    ((Count.const c).mul t) ((Count.const d).mul t) (Count.const k))
  refine (Emits.iteLt i (count_cut h) ((f r).append (f s))
    ((f r).append ((f s).append (f s)))).of_eq ?_
  intro z; split <;> simp

private theorem runs_free {g : Block} (hg : ComputesBlock g) (c : ℕ) :
    Runs g (fun n es => tItems ((4 * n + 1) * es.length) (freeTriples n es.length c)) := by
  intro α x n es he
  simp only [tItems, freeTriples, List.map_map, List.flatMap_map, Function.comp_def]
  apply Emits.loop (edge_count he)
  have h := he.lift
  have ht := count_off h (Count.index x)
  exact hg h ((count_q h).val (Count.const 64) (ht.add (vertex_count h))
    (ht.add (Count.const c)) (ht.add (Count.const 2)) (Count.const 1))

private theorem runs_pass {g : Block} (hg : ComputesBlock g) (c : ℕ) :
    Runs g (fun n es => tItems ((4 * n + 1) * es.length) (passTriples n es.length c)) := by
  intro α x n es he
  simp only [tItems, passTriples, List.map_flatMap, List.flatMap_assoc, List.map_map,
    List.flatMap_map, Function.comp_def]
  apply Emits.loop (vertex_count he)
  apply Emits.loop (edge_count he.lift)
  have h := he.lift.lift
  have v := (Count.index x).lift
  have i := Count.index (extend x)
  have t := count_grid h v i c
  exact hg h ((count_q h).val (Count.const 64) ((count_off h i).add v) t t (Count.const 1))

private theorem runs_port {g : Block} (hg : ComputesBlock g) (c : ℕ) :
    Runs g (fun n es => tItems ((4 * n + 1) * es.length) (portTriples n es c)) := by
  intro α x n es he
  simp only [tItems, portTriples, List.map_flatMap, List.flatMap_assoc, List.map_map,
    List.flatMap_map, Function.comp_def]
  apply Emits.loop (vertex_count he)
  apply Emits.loop (edge_count he.lift)
  have h := he.lift.lift
  have v := (Count.index x).lift
  have i := Count.index (extend x)
  have u := left_edge h i
  have w := right_edge h i
  have d := (v.sub (u.iteLt v (Count.const 1) (Count.const 0))).sub
    (w.iteLt v (Count.const 1) (Count.const 0))
  have o := count_off h i
  have r := (o.add (Count.const 3)).add d
  have y := o.add (Count.const c)
  have t := count_grid h v i c
  refine (hg h ((count_q h).val (Count.const 64) t (v.iteEq u y (v.iteEq w y r))
    (v.iteEq u o (v.iteEq w (o.add (Count.const 1)) r)) (Count.const 1))).of_eq ?_
  intro z; unfold dummyRank; split_ifs <;> rfl

private theorem runs_absorb {g : Block} (hg : ComputesBlock g) (c : ℕ) :
    Runs g (fun n es => tItems ((4 * n + 1) * es.length) (absorbTriples n es.length c)) := by
  intro α x n es he
  let h (a : α) (v e : ℕ) :=
    let m := (es a).length
    let w := 3 * (e * n a + v) + c
    let y := 3 * ((if e + 1 < m then e + 1 else 0) * n a + v) + c
    g (n a) (es a) (binVal ((4 * n a + 1) * m) 64 w y w 1)
  have go : Emits x (fun a => (List.range (n a)).flatMap (fun v =>
      (List.range (es a).length).flatMap (h a v))) := by
    apply Emits.loop (vertex_count he)
    apply Emits.loop (edge_count he.lift)
    have hg' := he.lift.lift
    have v := (Count.index x).lift
    have i := Count.index (extend x)
    have t := count_grid hg' v i c
    have j := i.add (Count.const 1)
    have y := count_grid hg' v (j.iteLt (edge_count hg') j (Count.const 0)) c
    exact hg hg' ((count_q hg').val (Count.const 64) t y t (Count.const 1))
  refine go.of_eq fun a => ?_
  simp only [tItems, absorbTriples, List.map_flatMap, List.flatMap_assoc, List.map_map,
    List.flatMap_map, Function.comp_def]
  refine List.flatMap_congr fun v _ => List.flatMap_congr fun e he => ?_
  have he' := List.mem_range.mp he
  have hmod : (e + 1) % (es a).length = if e + 1 < (es a).length then e + 1 else 0 := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show e + 1 = (es a).length by omega, Nat.mod_self]
  rw [hmod]

private theorem runs_color {g : Block} (hg : ComputesBlock g) : Runs g colorItems := by
  have hx : Runs g (fun n es => xItems ((4 * n + 1) * es.length) (3 * n * es.length)) := by
    simpa [XYZ, xItems] using runs_xyz hg 1 0 0 1 2 1
  have hy : Runs g (fun n es => yItems ((4 * n + 1) * es.length) (3 * n * es.length)) := by
    simpa [XYZ, yItems] using runs_xyz hg 4 0 1 0 2 1
  have hz : Runs g (fun n es => zItems ((4 * n + 1) * es.length) (3 * n * es.length)) := by
    simpa [XYZ, zItems] using runs_xyz hg 16 1 0 0 0 2
  have hf := ((runs_free hg 0).append (runs_free hg 1)).append (runs_free hg 2)
  have hp := ((runs_pass hg 0).append (runs_pass hg 1)).append (runs_pass hg 2)
  have ha := ((runs_absorb hg 0).append (runs_absorb hg 1)).append (runs_absorb hg 2)
  have hd := ((runs_port hg 0).append (runs_port hg 1)).append (runs_port hg 2)
  change Runs g (fun n es => colorItems n es)
  simpa only [colorItems, fourBinItems, colorTriples, tItems, List.map_append] using
    (((hx.append hy).append hz).append (((hf.append hp).append ha).append hd))

section
variable {α : Type} {x : α → Bits} {n : α → ℕ} {es : α → EdgeList}
private theorem count_bins (he : Emits x (fun a => encodeE (n a) (es a))) :
    Count x (fun a => bins (n a) (es a).length - 1) :=
  ((((Count.const 9).mul (vertex_count he)).add (Count.const 3)).mul (edge_count he)).sub
    (Count.const 1)
private theorem count_target (he : Emits x (fun a => encodeE (n a) (es a))) :
    Count x (fun a => target (n a) (es a).length) := by
  have h := count_q he
  have j := h.sub (Count.const 1)
  exact h.val (Count.const 85) j j j (Count.const 5)
variable {q B k : α → ℕ}
private theorem Count.modulus (h : Count x q) : Count x (fun a => modulus (q a)) :=
  ((Count.const 2).mul h).add (Count.const 3)
private theorem Count.width (h : Count x q) (g : Count x B) :
    Count x (fun a => width (q a) (B a)) :=
  (h.modulus.mul (g.add ((Count.const 4).mul (g.add (Count.const 1))))).sub (Count.const 1)
private theorem Count.size (h : Count x q) (g : Count x B) (d : Count x k) :
    Count x (fun a => size (q a) (B a) (k a)) :=
  h.modulus.mul (d.add (g.add (Count.const 1)))
private theorem Count.square (h : Count x q) : Count x (fun a => square (q a)) :=
  (((Count.const 2).mul h).add (Count.const 1)).pow 2
private theorem Count.high (h : Count x q) : Count x (fun a => high (q a)) :=
  (h.mul h.square).add (Count.const 1)
private theorem Count.reward (h : Count x q) (d : Count x k) :
    Count x (fun a => reward (q a) (k a)) := h.high.add d.square
private theorem Count.total (h : Count x q) (g : Count x B) :
    Count x (fun a => total (q a) (B a)) := by
  have t := ((Count.const 2).mul (h.width g)).add (Count.const 1)
  exact ((h.add (Count.const 1)).mul t).add (Count.const 2)
private theorem Count.half (h : Count x q) (g : Count x B) :
    Count x (fun a => base (q a) (UnitFlowShopChainsWeightedCompletion.total (q a) (B a)) / 2) :=
  (((h.total g).add (Count.const 1)).mul ((h.high.add h.square).add (Count.const 1))).of_eq
    (fun a => by unfold base; rw [Nat.mul_div_cancel_left _ (by decide)])
private theorem Count.C (h : Count x q) (g : Count x B) :
    Count x (fun a => base (q a) (UnitFlowShopChainsWeightedCompletion.total (q a) (B a))) :=
  (Count.const 2).mul (((h.total g).add (Count.const 1)).mul
    ((h.high.add h.square).add (Count.const 1)))
private theorem Count.entry (h : Count x k) : Emits x (fun a => delimit (bitEncode (k a))) :=
  h.bin.post polyDelimit
private theorem Count.copies (h : Count x n) (r : Count x k) :
    Emits x (fun a => bitEncode (List.replicate (n a) (k a))) := by
  refine (h.rep r.entry).of_eq fun a => ?_
  simp [bitEncode, BitstringEncoding.toEncoding]
private theorem Count.mask (h : Count x n) : Emits x (fun a => chainMask (n a)) := by
  have hh := (h.sub (Count.const 1)).rep (Emits.const [true])
  refine (hh.append (Emits.const [false])).of_eq fun a => ?_
  simp [chainMask]
private theorem encode_join (xs ys : List ℕ) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  simp [bitEncode, BitstringEncoding.toEncoding]
private theorem encode_blocks (xs : List ℕ) (f : ℕ → List ℕ) :
    bitEncode (xs.flatMap f) = xs.flatMap fun a => bitEncode (f a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons, encode_join, List.flatMap_cons, ih]
private theorem encode_cons_nat (a : ℕ) (l : List ℕ) :
    bitEncode (a :: l) = delimit (bitEncode a) ++ bitEncode l := rfl
private theorem encode_nil_nat : bitEncode ([] : List ℕ) = [] := rfl
private theorem emit_frame (h : Count x q) (g : Count x B) :
    Emits x (fun a => bitEncode (frameWeights (q a) (width (q a) (B a))
      (base (q a) (total (q a) (B a))))) := by
  have C := h.C g
  have w := h.width g
  simp only [frameWeights, encode_join, encode_blocks, encode_cons_nat, encode_nil_nat]
  refine ((w.copies C).append (Emits.loop h ?_)).append
    (C.entry.append (C.entry.append (Emits.const [])))
  have z := h.lift.reward (Count.index x)
  exact ((C.lift.add z).entry.append ((C.lift.sub z).entry.append (Emits.const []))).append
    ((w.lift.sub (Count.const 2)).copies C.lift)
private theorem emit_items (he : Emits x (fun a => encodeE (n a) (es a))) :
    Emits x (fun a => bitEncode ((colorItems (n a) (es a)).flatMap
      (itemWeights (bins (n a) (es a).length - 1) (target (n a) (es a).length)
        (base (bins (n a) (es a).length - 1)
          (total (bins (n a) (es a).length - 1) (target (n a) (es a).length)))))) := by
  let f : Block := fun v E a =>
    let q := bins v E.length - 1
    let B := target v E.length
    bitEncode (itemWeights q B (base q (total q B)) a)
  have hf : ComputesBlock f := by
    intro β y v E i hg hi
    have p := count_bins hg
    have t := count_target hg
    have C := p.C t
    simp only [f, itemWeights, encode_join, encode_cons_nat, encode_nil_nat]
    exact (((C.sub p.high).entry.append (Emits.const [])).append
      (((p.size t hi).sub (Count.const 2)).copies C)).append
        ((C.add p.high).entry.append (Emits.const []))
  simp only [encode_blocks]; exact runs_color hf he
private theorem emit_arcs (he : Emits x (fun a => encodeE (n a) (es a))) :
    Emits x (fun a => bitEncode (ofGraph (n a) (es a)).2.1) := by
  let f : Block := fun v E a =>
    chainMask (size (bins v E.length - 1) (target v E.length) a)
  have hf : ComputesBlock f := by
    intro β y v E i hg hi
    exact ((count_bins hg).size (count_target hg) hi).mask
  have p := count_bins he
  have w := p.width (count_target he)
  have m := (((p.add (Count.const 1)).mul w).add (Count.const 2)).mask
  exact (m.append (runs_color hf he)).post isPolyTime_maskToArcs
private theorem emit_bound (he : Emits x (fun a => encodeE (n a) (es a))) :
    Emits x (fun a => bitEncode (ofGraph (n a) (es a)).2.2) := by
  have l : Count x (fun a => (colorItems (n a) (es a)).length) := by
    have h : ComputesBlock (fun _ _ _ => [false]) := fun _ _ => Emits.const _
    refine (runs_color (g := fun _ _ _ => [false]) h he).of_eq fun a => ?_
    dsimp only
    induction colorItems (n a) (es a) with
    | nil => rfl
    | cons v vs ih => rw [List.flatMap_cons, ih, List.length_cons]; simp [unary,
        List.replicate_succ]
  have p := count_bins he
  have t := count_target he
  have w := p.width t
  have N := p.total t
  have h1 := (p.half t).mul (N.mul (N.add (Count.const 3)))
  have h2 := ((Count.const 2).mul p.high).mul (((p.add (Count.const 1)).mul
    (w.add (Count.const 1))).sub l)
  have h3 := (Count.const 3).mul (p.sum (h := fun a i => reward (bins (n a) (es a).length - 1) i)
    (p.lift.reward (Count.index x)))
  exact ((h1.add h2).sub h3).bin
end

private theorem poly_graph : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ n es, f (encodeE n es) = bitEncode (ofGraph n es) := by
  let x := fun a : ℕ × EdgeList => encodeE a.1 a.2
  have he : Emits x (fun a => encodeE a.1 a.2) := Emits.id x
  have hf := emit_frame (count_bins he) (count_target he)
  have hw : Emits x (fun a => bitEncode (ofGraph a.1 a.2).1) :=
    (hf.append (emit_items he)).of_eq (fun _ => (encode_join _ _).symm)
  obtain ⟨f, hp, h⟩ := (hw.post polyDelimit).append
    (((emit_arcs he).post polyDelimit).append (emit_bound he))
  exact ⟨f, hp, fun n es => h (n, es)⟩

private theorem satDec_polyManyOneRed_lagDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec lagDec := by
  obtain ⟨f, hf, hg⟩ := poly_graph
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, hx, hn, hm, he⟩ := colour_input x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx, hg, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true]
  simp only [lagDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [← graph_spec n es hn hm he]
  exact and_iff_right (fun e h => ⟨(he e h).1, (he e h).2.1⟩)

/-- **SAT reduces to FLOW SHOP `F2|p_ij=1;chains|∑ w_i C_i`.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Tanaev, Sotskov and Strusevich (1994); Brucker and Knust,
scheduling classification, class `f_nop`. -/
public theorem satDec_polyManyOneRed_unitFlowShopChainsWeightedCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitFlowShopChainsWeightedCompletionDec := by
  rw [dec_eq_lagDec]
  exact satDec_polyManyOneRed_lagDec

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion
