/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Nat.Prime.Defs
import MathlibExt.Data.Finset.PeriodicCount
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Periodic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# How much memory a blind controller needs

A robot sees nothing. The world goes through $m \ge 1$ situations in turn, and in each situation
exactly one button is right, a different one in each of the $m$ situations. The robot has $M$ memory
states and a fixed deterministic rule: in each memory state it presses one button and moves to the
next memory state. What fraction of the steps can it get right?

Exactly $d/m$ in the long run, where $d$ is the largest divisor of $m$ with $d \le M$. In $T$ steps
a controller is right at most $dT/m + M$ times, and some controller with $d$ memory states is right
$d$ times in each period. For a prime $m$, a controller with fewer than $m$ memory states is right
at most $T/m + M$ times in $T$ steps.

**Setting.** Times are $0, 1, 2, \dots$; the memory state at time $t$ is
$\mathrm{next}^t(\mathrm{start})$, so $M \ge 1$. The right buttons $\mathrm{target}(t)$ are
$m$-periodic and distinct within a period. Only deterministic rules are considered.

* The number of right presses in $T$ steps.
* The bound $m\,h(T) \le dT + mM$, and its form for a prime $m$ and $M < m$.
* A controller with $d$ memory states, right exactly at the times $t$ with $t \bmod m < d$.
* The greatest long-run fraction $d/m$.

**Example.** For six situations, one, two, three, four and six memory states give the greatest
fractions $1/6$, $1/3$, $1/2$, $1/2$ and $1$; for five situations, four memory states give $1/5$
(see the tests).

## References

* E. A. Hansen, *Solving POMDPs by searching in policy space*, UAI 1998.
* N. Meuleau, K.-E. Kim, L. P. Kaelbling and A. R. Cassandra, *Solving POMDPs by searching the space
  of finite policies*, UAI 1999.
-/

@[expose] public section

open Finset Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision.BlindControllerMemory

variable {Mem B : Type*}

/-- **Number of right presses of a blind controller.** For a rule $\mathrm{next}$ from memory states
to memory states, a button $\mathrm{press}(s)$ for each memory state $s$, a start state and right
buttons $\mathrm{target}(t)$, the number of times $t \in \{0, \dots, T - 1\}$ at which the button
pressed in the memory state $\mathrm{next}^t(\mathrm{start})$ is $\mathrm{target}(t)$. The
controller sees nothing: its memory state at time $t$ depends only on $t$.

Source: introduced here as notation; with a finite set of memory states the controller is a
deterministic finite-state controller, as in E. A. Hansen, *Solving POMDPs by searching in policy
space*, UAI 1998, and N. Meuleau, K.-E. Kim, L. P. Kaelbling and A. R. Cassandra, *Solving POMDPs by
searching the space of finite policies*, UAI 1999, here without observations. -/
def hits [DecidableEq B] (next : Mem → Mem) (press : Mem → B) (start : Mem) (target : ℕ → B)
    (T : ℕ) : ℕ :=
  ((range T).filter fun t ↦ press (next^[t] start) = target t).card

/-! ### Upper bound -/

-- More steps give at least as many hits.
private theorem hits_mono [DecidableEq B] (next : Mem → Mem) (press : Mem → B) (start : Mem)
    (target : ℕ → B) {T T' : ℕ} (h : T ≤ T') :
    hits next press start target T ≤ hits next press start target T' :=
  card_le_card (filter_subset_filter _ (range_subset_range.mpr h))

/-- **For $m$-periodic right buttons distinct within a period, a deterministic blind controller with
$M$ memory states has $m\,h(T) \le dT + mM$, where $h(T)$ counts its right presses in $T$ steps and
$d$ is the largest divisor of $m$ with $d \le M$.** Let $m \ge 0$ and let $\mathrm{target} :
\mathbb{N} \to B$ give the right button at each time, $m$-periodic ($\mathrm{target}(t + m) =
\mathrm{target}(t)$) with $\mathrm{target}(0), \dots, \mathrm{target}(m - 1)$ distinct. A blind
controller has a finite set of $M$ memory states, a rule $\mathrm{next}$ from memory states to
memory states, a button $\mathrm{press}(s)$ for each memory state $s$ and a start state; its memory
state at time $t$ is $\mathrm{next}^t(\mathrm{start})$. Let $d$ be the largest divisor of $m$ with
$d \le M$. Then for every such controller and every $T$, the number $h(T)$ of right presses at the
times $0, \dots, T - 1$ satisfies $$m\, h(T) \le d\, T + m M.$$ For $m = 0$ the left side is $0$.

Source: derived here, with its proof. -/
theorem hits_le [Fintype Mem] [DecidableEq B] {m d : ℕ} {target : ℕ → B}
    (hper : ∀ t, target (t + m) = target t)
    (hinj : ∀ s t, s < m → t < m → target s = target t → s = t)
    (hd : IsGreatest {e | e ∣ m ∧ e ≤ Fintype.card Mem} d)
    (next : Mem → Mem) (press : Mem → B) (start : Mem) (T : ℕ) :
    m * hits next press start target T ≤ d * T + m * Fintype.card Mem := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  set n := Fintype.card Mem with hn
  -- two equal states among the first n + 1
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (n + 1) ↦ next^[k] start) (by simp [hn])
  obtain ⟨i, j, hij, hjn, hsij⟩ : ∃ i j, i < j ∧ j ≤ n ∧ next^[i] start = next^[j] start := by
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hab) with h | h
    · exact ⟨a, b, h, Nat.lt_succ_iff.mp b.2, heq⟩
    · exact ⟨b, a, h, Nat.lt_succ_iff.mp a.2, heq.symm⟩
  set p := j - i with hpdef
  have hp : 0 < p := by omega
  -- from time i on the states repeat with period p
  have hrep : ∀ r k, next^[i + r + p * k] start = next^[i + r] start := by
    intro r k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show i + r + p * (k + 1) = r + p * k + j by rw [mul_add, mul_one]; omega,
        Function.iterate_add_apply, ← hsij,
        ← Function.iterate_add_apply, show r + p * k + i = i + r + p * k by omega, ih]
  have hstate : ∀ t, i ≤ t → next^[t] start = next^[i + (t - i) % p] start := by
    intro t ht
    rw [← hrep ((t - i) % p) ((t - i) / p), add_assoc, Nat.mod_add_div]
    congr 1
    omega
  have htarget : ∀ t, target t = target (t % m) := fun t ↦
    ((show Function.Periodic target m from hper).map_mod_nat t).symm
  set H := (range T).filter fun t ↦ press (next^[t] start) = target t with hH
  set L := Nat.lcm p m with hL
  have hL0 : 0 < L := Nat.lcm_pos hp hm
  -- the hits from time i on: at most one per position of the cycle and block of L times
  have hlate : (H.filter fun t ↦ i ≤ t).card ≤ p * ((T - i) / L + 1) := by
    have hmaps : Set.MapsTo (fun t ↦ ((t - i) % p, (t - i) / L))
        ((H.filter fun t ↦ i ≤ t : Finset ℕ) : Set ℕ)
        ((range p ×ˢ range ((T - i) / L + 1) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro t ht
      rw [mem_coe, hH, mem_filter, mem_filter, mem_range] at ht
      rw [mem_coe, mem_product, mem_range, mem_range]
      refine ⟨Nat.mod_lt _ hp, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))⟩
    have hinjOn : Set.InjOn (fun t ↦ ((t - i) % p, (t - i) / L))
        (H.filter fun t ↦ i ≤ t : Finset ℕ) := by
      intro t ht t' ht' heq'
      rw [mem_coe, hH, mem_filter, mem_filter, mem_range] at ht ht'
      simp only [Prod.mk.injEq] at heq'
      have hs : next^[t] start = next^[t'] start := by
        rw [hstate t ht.2, hstate t' ht'.2, heq'.1]
      have hmod : t % m = t' % m := by
        refine hinj _ _ (Nat.mod_lt _ hm) (Nat.mod_lt _ hm) ?_
        rw [← htarget, ← htarget, ← ht.1.2, ← ht'.1.2, hs]
      have h1 : t - i ≡ t' - i [MOD p] := heq'.1
      have h2 : t - i ≡ t' - i [MOD m] := by
        refine Nat.ModEq.add_right_cancel' i ?_
        rw [Nat.sub_add_cancel ht.2, Nat.sub_add_cancel ht'.2]
        exact hmod
      have h3 : (t - i) % L = (t' - i) % L := Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨h1, h2⟩
      have h4 := Nat.mod_add_div (t - i) L
      have h5 := Nat.mod_add_div (t' - i) L
      rw [h3, heq'.2] at h4
      omega
    calc (H.filter fun t ↦ i ≤ t).card ≤ (range p ×ˢ range ((T - i) / L + 1)).card :=
          card_le_card_of_injOn _ hmaps hinjOn
      _ = p * ((T - i) / L + 1) := by rw [card_product, card_range, card_range]
  -- the hits before time i
  have hearly : (H.filter fun t ↦ ¬ i ≤ t).card ≤ i := by
    calc (H.filter fun t ↦ ¬ i ≤ t).card ≤ (range i).card := by
          refine card_le_card fun t ht ↦ ?_
          simp only [mem_filter, mem_range] at ht ⊢
          omega
      _ = i := card_range i
  have hsplit := card_filter_add_card_filter_not (s := H) (fun t ↦ i ≤ t)
  -- the arithmetic
  have hg : Nat.gcd p m ≤ d := hd.2 ⟨Nat.gcd_dvd_right p m, (Nat.gcd_le_left m hp).trans (by omega)⟩
  have hgl : Nat.gcd p m * L = p * m := Nat.gcd_mul_lcm p m
  have hblocks : m * (p * ((T - i) / L)) ≤ d * T := by
    calc m * (p * ((T - i) / L)) = Nat.gcd p m * (L * ((T - i) / L)) := by
          rw [← mul_assoc, ← mul_assoc, mul_comm m p, ← hgl]
      _ ≤ Nat.gcd p m * (T - i) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ d * T := Nat.mul_le_mul hg (Nat.sub_le _ _)
  change m * H.card ≤ d * T + m * n
  rw [← hsplit]
  have : m * (H.filter fun t ↦ i ≤ t).card + m * (H.filter fun t ↦ ¬ i ≤ t).card ≤
      m * (p * ((T - i) / L)) + m * p + m * i := by
    have := Nat.mul_le_mul_left m hlate
    have := Nat.mul_le_mul_left m hearly
    rw [mul_add, mul_one] at *
    linarith
  rw [mul_add]
  have hip : m * p + m * i ≤ m * n := by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  linarith

/-- **For a prime number $m$ of situations, fewer than $m$ memory states press the right button at
most $T/m + M$ times in $T$ steps.** Let $m$ be prime and let $\mathrm{target} : \mathbb{N} \to B$
give the right button at each time, $m$-periodic ($\mathrm{target}(t + m) = \mathrm{target}(t)$)
with $\mathrm{target}(0), \dots, \mathrm{target}(m - 1)$ distinct. A blind controller has a finite
set of $M$ memory states, a rule $\mathrm{next}$ from memory states to memory states, a button
$\mathrm{press}(s)$ for each memory state $s$ and a start state; its memory state at time $t$ is
$\mathrm{next}^t(\mathrm{start})$. If $M < m$, then the number $h(T)$ of right presses at the times
$0, \dots, T - 1$ satisfies $m\, h(T) \le T + m M$.

Source: derived here, with its proof. -/
theorem hits_le_of_prime [Fintype Mem] [DecidableEq B] {m : ℕ} {target : ℕ → B}
    (hp : m.Prime) (hM : Fintype.card Mem < m) (hper : ∀ t, target (t + m) = target t)
    (hinj : ∀ s t, s < m → t < m → target s = target t → s = t)
    (next : Mem → Mem) (press : Mem → B) (start : Mem) (T : ℕ) :
    m * hits next press start target T ≤ T + m * Fintype.card Mem := by
  have hpos : 0 < Fintype.card Mem := Fintype.card_pos_iff.mpr ⟨start⟩
  have hd : IsGreatest {e | e ∣ m ∧ e ≤ Fintype.card Mem} 1 := by
    refine ⟨⟨one_dvd m, hpos⟩, fun e ⟨he, heM⟩ ↦ ?_⟩
    rcases (Nat.dvd_prime hp).mp he with rfl | rfl
    · exact le_rfl
    · omega
  simpa using hits_le hper hinj hd next press start T

/-! ### A controller with $d$ right presses per period -/

-- Over one period, the times with residue below d number d.
private theorem card_filter_mod_lt {m d : ℕ} (hdm : d ≤ m) (j : ℕ) :
    ((range (j * m)).filter fun t ↦ t % m < d).card = j * d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.le_zero.1 hdm]
  rw [Finset.card_filter_periodic m j hm (fun t ↦ t % m < d) fun t ↦ by rw [Nat.mod_mod]]
  have : ((range m).filter fun t ↦ t % m < d) = range d := by
    ext t
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨ht, h⟩
      rwa [Nat.mod_eq_of_lt ht] at h
    · intro ht
      exact ⟨ht.trans_le hdm, by rwa [Nat.mod_eq_of_lt (ht.trans_le hdm)]⟩
  rw [this, card_range]

/-- **For $m \ge 1$ situations in turn with distinct right buttons and a positive divisor $d$ of
$m$, a blind controller that uses $d$ memory states can press the right button exactly $d$ times in
each period.** Let $m \ge 1$ and let $\mathrm{target} : \mathbb{N} \to B$ give the right button at
each time, $m$-periodic ($\mathrm{target}(t + m) = \mathrm{target}(t)$) with $\mathrm{target}(0),
\dots, \mathrm{target}(m - 1)$ distinct. Let $d$ be a divisor of $m$ with $d \ge 1$, and let the
controller have a finite set of $M \ge d$ memory states. There are a rule, buttons and a start state
such that

1. the right button is pressed at time $t$ exactly when $t \bmod m < d$;
2. the number of right presses at the times $0, \dots, jm - 1$ is $jd$, for every $j \ge 0$.

For $d = 1$ the right button is pressed once per period.

Source: derived here, with its proof. -/
theorem exists_hits_eq [Fintype Mem] [DecidableEq B] {m d : ℕ} {target : ℕ → B} (hm : 0 < m)
    (hper : ∀ t, target (t + m) = target t)
    (hinj : ∀ s t, s < m → t < m → target s = target t → s = t)
    (hdm : d ∣ m) (hd0 : 0 < d) (hdM : d ≤ Fintype.card Mem) :
    ∃ (next : Mem → Mem) (press : Mem → B) (start : Mem),
      (∀ t, press (next^[t] start) = target t ↔ t % m < d) ∧
      ∀ j, hits next press start target (j * m) = j * d := by
  classical
  have hdle : d ≤ m := Nat.le_of_dvd hm hdm
  set e := Fintype.equivFin Mem
  have hn : 0 < Fintype.card Mem := by omega
  -- d states in a cycle
  let next : Mem → Mem := fun s ↦
    if h : (e s).val + 1 < d then e.symm ⟨(e s).val + 1, by omega⟩ else e.symm ⟨0, hn⟩
  let press : Mem → B := fun s ↦ target (e s).val
  let start : Mem := e.symm ⟨0, hn⟩
  have hstate : ∀ t, (e (next^[t] start)).val = t % d := by
    intro t
    induction t with
    | zero => simp [start]
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      have hlt : t % d < d := Nat.mod_lt _ hd0
      have hsucc : (t + 1) % d = (t % d + 1) % d := by
        have := Nat.mod_add_div t d
        rw [show t + 1 = (t % d + 1) + d * (t / d) by omega, Nat.add_mul_mod_self_left]
      by_cases h : t % d + 1 < d
      · simp only [next, ih, h, dite_true, Equiv.apply_symm_apply]
        rw [hsucc, Nat.mod_eq_of_lt h]
      · simp only [next, ih, h, dite_false, Equiv.apply_symm_apply]
        rw [hsucc, show t % d + 1 = d by omega, Nat.mod_self]
  have htarget : ∀ t, target t = target (t % m) := fun t ↦
    ((show Function.Periodic target m from hper).map_mod_nat t).symm
  have hhit : ∀ t, press (next^[t] start) = target t ↔ t % m < d := by
    intro t
    simp only [press, hstate]
    rw [htarget t, ← Nat.mod_mod_of_dvd t hdm]
    constructor
    · intro h
      have := hinj _ _ ((Nat.mod_lt _ hd0).trans_le hdle) (Nat.mod_lt _ hm) h
      rw [← this]
      exact Nat.mod_lt _ hd0
    · intro h
      rw [Nat.mod_eq_of_lt h]
  refine ⟨next, press, start, hhit, fun j ↦ ?_⟩
  rw [hits, filter_congr fun t _ ↦ hhit t]
  exact card_filter_mod_lt hdle j

/-! ### The greatest long-run fraction -/

/-- **For $m \ge 1$ situations in turn with distinct right buttons and $M \ge 1$ memory states, the
greatest long-run fraction of right presses of a deterministic blind controller is $d/m$, where $d$
is the largest divisor of $m$ with $d \le M$.** Let $m \ge 1$ and let $\mathrm{target} : \mathbb{N}
\to B$ give the right button at each time, $m$-periodic ($\mathrm{target}(t + m) =
\mathrm{target}(t)$) with $\mathrm{target}(0), \dots, \mathrm{target}(m - 1)$ distinct. Let the
controllers have memory states in a fixed finite set of $M$ elements; let $d$ be the largest divisor
of $m$ with $d \le M$. Among the numbers $r$ for which some controller has $h(T)/T \to r$ as $T \to
\infty$, with $h(T)$ its number of right presses at the times $0, \dots, T - 1$, the greatest is
$d/m$: some controller has the limit $d/m$ and none has a larger limit. Controllers whose fraction
has no limit are not among them.

For $m = 1$, and whenever $M \ge m$, $d = m$ and the greatest fraction is $1$.

Source: derived here, with its proof. -/
theorem isGreatest_longRunFraction [Fintype Mem] [DecidableEq B] {m d : ℕ} {target : ℕ → B}
    (hm : 0 < m) (hper : ∀ t, target (t + m) = target t)
    (hinj : ∀ s t, s < m → t < m → target s = target t → s = t)
    (hd : IsGreatest {e | e ∣ m ∧ e ≤ Fintype.card Mem} d) :
    IsGreatest {r : ℝ | ∃ (next : Mem → Mem) (press : Mem → B) (start : Mem),
      Tendsto (fun T : ℕ ↦ (hits next press start target T : ℝ) / T) atTop (𝓝 r)}
      ((d : ℝ) / m) := by
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · rw [h] at hd
      exact absurd (zero_dvd_iff.mp hd.1.1) hm.ne'
    · exact h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨?_, ?_⟩
  · obtain ⟨next, press, start, -, hj⟩ := exists_hits_eq hm hper hinj hd.1.1 hd0 hd.1.2
    refine ⟨next, press, start, ?_⟩
    have hbounds : ∀ T : ℕ, 0 < T →
        (d : ℝ) / m - d / T ≤ (hits next press start target T : ℝ) / T ∧
          (hits next press start target T : ℝ) / T ≤ (d : ℝ) / m + d / T := by
      intro T hT
      have hTR : (0 : ℝ) < T := by exact_mod_cast hT
      set j := T / m with hjdef
      have hT1 : (T : ℝ) ≤ j * m + m := by exact_mod_cast (Nat.lt_div_mul_add hm).le
      have hT2 : (j : ℝ) * m ≤ T := by exact_mod_cast Nat.div_mul_le_self T m
      have hlo : ((j : ℝ) * d) ≤ hits next press start target T := by
        have := hits_mono next press start target (Nat.div_mul_le_self T m)
        rw [hj j] at this
        exact_mod_cast this
      have hhi : (hits next press start target T : ℝ) ≤ ((j : ℝ) + 1) * d := by
        have := hits_mono next press start target (show T ≤ (j + 1) * m by
          have := Nat.lt_div_mul_add (a := T) hm
          rw [← hjdef] at this
          rw [add_mul, one_mul]
          omega)
        rw [hj (j + 1)] at this
        exact_mod_cast this
      constructor
      · have hkey : (d : ℝ) / m ≤ ((j : ℝ) * d + d) / T := by
          rw [div_le_div_iff₀ hmR hTR]
          nlinarith
        calc (d : ℝ) / m - d / T ≤ ((j : ℝ) * d + d) / T - d / T := by linarith
          _ = (j : ℝ) * d / T := by ring
          _ ≤ (hits next press start target T : ℝ) / T :=
            div_le_div_of_nonneg_right hlo hTR.le
      · have hkey : (j : ℝ) * d / T ≤ (d : ℝ) / m := by
          rw [div_le_div_iff₀ hTR hmR]
          nlinarith
        calc (hits next press start target T : ℝ) / T ≤ ((j : ℝ) + 1) * d / T :=
              div_le_div_of_nonneg_right hhi hTR.le
          _ = (j : ℝ) * d / T + d / T := by ring
          _ ≤ (d : ℝ) / m + d / T := by linarith
    have h1 : Tendsto (fun T : ℕ ↦ (d : ℝ) / m - d / T) atTop (𝓝 ((d : ℝ) / m)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
    have h2 : Tendsto (fun T : ℕ ↦ (d : ℝ) / m + d / T) atTop (𝓝 ((d : ℝ) / m)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (d : ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
      (eventually_atTop.mpr ⟨1, fun T hT ↦ (hbounds T hT).1⟩)
      (eventually_atTop.mpr ⟨1, fun T hT ↦ (hbounds T hT).2⟩)
  · rintro r ⟨next, press, start, hr⟩
    have hb : ∀ T : ℕ, (hits next press start target T : ℝ) / T ≤
        (d : ℝ) / m + (Fintype.card Mem : ℝ) / T := by
      intro T
      rcases Nat.eq_zero_or_pos T with rfl | hT
      · simp only [CharP.cast_eq_zero, div_zero, add_zero]
        positivity
      · have hTR : (0 : ℝ) < T := by exact_mod_cast hT
        have h : ((m * hits next press start target T : ℕ) : ℝ) ≤
            ((d * T + m * Fintype.card Mem : ℕ) : ℝ) := by
          exact_mod_cast hits_le hper hinj hd next press start T
        push_cast at h
        rw [div_add_div _ _ hmR.ne' hTR.ne', div_le_div_iff₀ hTR (by positivity)]
        nlinarith
    have h2 : Tendsto (fun T : ℕ ↦ (d : ℝ) / m + (Fintype.card Mem : ℝ) / T) atTop
        (𝓝 ((d : ℝ) / m)) := by
      simpa using (tendsto_const_nhds (x := (d : ℝ) / m)).add
        (tendsto_const_div_atTop_nhds_zero_nat (Fintype.card Mem : ℝ))
    exact le_of_tendsto_of_tendsto' hr h2 hb

end Cslib.Algorithms.Lean.MarkovDecision.BlindControllerMemory
