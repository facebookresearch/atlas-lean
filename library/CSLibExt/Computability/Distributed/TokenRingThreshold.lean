/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.SelfStabilization
public import CSLibExt.Computability.Distributed.TokenRing
public import Mathlib.Algebra.Ring.Periodic
-- Reuse the private move lemmas of `TokenRing` and the potential argument of
-- `TokenRingConvergence`, whose helpers hold for any number of colors.
import all CSLibExt.Computability.Distributed.TokenRing
import all CSLibExt.Computability.Distributed.TokenRingConvergence

/-!
# Sharp state-count threshold for Dijkstra's token ring

`central_daemon_lts m K` is Dijkstra's `K`-state token ring on `m + 1` machines
(`CSLibExt.Computability.Distributed.TokenRing`) as a transition system: a step lets one
privileged machine make its move. For `m ≥ 1` and `K ≥ 2`,
`self_stabilizing_iff_state_count_and_token_circulation` proves four facts.

* Every configuration has a step.
* With every infinite execution admitted, the ring is self-stabilizing for `Legit` (exactly one
  privileged machine) exactly when `m ≤ K`.
* For `K < m`, some infinite execution with a positive period visits only illegitimate
  configurations.
* In an infinite execution from a legitimate configuration, the privilege moves one machine
  forward at each step.

## Proof outline

Convergence for `m ≤ K` uses the potential argument of
`CSLibExt.Computability.Distributed.TokenRingConvergence`. It needs a configuration with a color
`c` that no machine other than `0` holds. From there on, the machines holding `c` form an initial
segment starting at machine `0`. A weighted count of disagreeing neighbors, plus `m + 1` times the
number of increments machine `0` needs to reach `c`, decreases at every step until the
configuration is constant, and a constant configuration is legitimate. Such a color exists in the
first configuration, or machines `1, …, m` hold every color. With at least `m` colors, they then
hold pairwise distinct colors, and the first move of a machine other than `0` erases one. That
move comes at the first or the second step, because machine `0` is not privileged right after its
own move.

For `2 ≤ K < m`, the execution starts with counters `0` on machines `0, …, m - K` and
`K - 1, K - 2, …, 0` on machines `m - K + 1, …, m`. Machines `0, …, m - K - 1` move in increasing
order, then machines `m, m - 1, …, m - K`. After these `m + 1` moves every counter has gained one,
so repeating the round gives an execution of period `K * (m + 1)`. Machines `0` and `m` are both
privileged in its first configuration. Legitimacy is closed under steps and the execution returns
to its first configuration, so none of its configurations is legitimate.

The privilege circulates because the moving machine loses its privilege, no machine other than it
and its successor changes status, and some machine is always privileged.
-/

namespace Cslib.Distributed.TokenRing

@[expose] public section

/-- On a ring of `m + 1` machines, configurations assign one counter modulo `K` to each machine
(an integer counter when `K = 0`). There is a single transition label. A transition from `x` to
`y` exists exactly when one privileged machine makes its prescribed move in `x` and all other
machines keep their values. -/
def central_daemon_lts (m K : ℕ) : Cslib.LTS (ZMod (m + 1) → ZMod K) Unit where
  Tr := fun x _ y ↦ Step x y

end

/-! ### Counters and indices -/

private lemma one_ne_zero_of_two_le {K : ℕ} (hK : 2 ≤ K) : (1 : ZMod K) ≠ 0 :=
  haveI : Fact (1 < K) := ⟨hK⟩
  one_ne_zero

private lemma cast_ne_zero_of_pos {m q : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) :
    (q : ZMod (m + 1)) ≠ 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  exact cast_succ_ne_zero (by omega)

private lemma val_cast_sub_one {m q : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) :
    ((q : ZMod (m + 1)) - 1).val = q - 1 := by
  rw [← Nat.cast_pred (by omega), ZMod.val_natCast_of_lt (by omega)]

/-! ### Circulation of the privilege -/

/-- On a ring of at least two machines, with `1 ≠ 0` modulo `K`, a privileged machine is not
privileged right after its own move. -/
private lemma not_privileged_update_self {n K : ℕ} (hn : 1 ≤ n) (hK : (1 : ZMod K) ≠ 0)
    {x : ZMod (n + 1) → ZMod K} {i : ZMod (n + 1)} (hp : privileged x i) :
    ¬ privileged (Function.update x i (moveVal x i)) i := by
  by_cases hi : i = 0
  · subst hi
    rw [priv_zero, Function.update_self, Function.update_of_ne (neg_one_ne_zero_of hn),
      moveVal_zero, ← priv_zero.mp hp]
    intro h
    exact hK (by simpa using h)
  · have hpre : i - 1 ≠ i := fun h => one_ne_zero_of hn (by simpa using h)
    rw [priv_ne hi, Function.update_self, Function.update_of_ne hpre, moveVal_ne hi, not_not]

/-- On a ring of at least two machines, with `1 ≠ 0` modulo `K`, if `i` is the only privileged
machine of `x`, then `i + 1` is the only privileged machine after any step from `x`. -/
private lemma privileged_step_iff {n K : ℕ} (hn : 1 ≤ n) (hK : (1 : ZMod K) ≠ 0)
    {x y : ZMod (n + 1) → ZMod K} {i : ZMod (n + 1)} (hx : ∀ j, privileged x j ↔ j = i)
    (hs : Step x y) : ∀ j, privileged y j ↔ j = i + 1 := by
  obtain ⟨k, hk, rfl⟩ := hs
  obtain rfl : k = i := (hx k).mp hk
  have honly : ∀ j, privileged (Function.update x k (moveVal x k)) j → j = k + 1 := by
    intro j hj
    by_contra hjs
    by_cases hjk : j = k
    · exact not_privileged_update_self hn hK hk (hjk ▸ hj)
    · exact hjk ((hx j).mp ((privileged_update_of_ne hjk hjs).mp hj))
  obtain ⟨j, hj⟩ := exists_privileged (Function.update x k (moveVal x k))
  intro j'
  refine ⟨honly j', ?_⟩
  rintro rfl
  rwa [← honly j hj]

/-- On a ring of at least two machines with at least two states, an infinite execution from a
legitimate configuration has a machine `i` such that `i + t` is the only privileged machine at
time `t`. -/
private lemma privileged_iff_eq_add {m K : ℕ} (hm : 1 ≤ m) (hK : 2 ≤ K)
    (ss : ℕ → ZMod (m + 1) → ZMod K) (hstep : ∀ t, Step (ss t) (ss (t + 1)))
    (h0 : Legit (ss 0)) :
    ∃ i : ZMod (m + 1), ∀ (t : ℕ) (j : ZMod (m + 1)),
      privileged (ss t) j ↔ j = i + (t : ZMod (m + 1)) := by
  obtain ⟨i, hi, huniq⟩ := h0
  refine ⟨i, fun t => ?_⟩
  induction t with
  | zero =>
    intro j
    rw [Nat.cast_zero, add_zero]
    exact ⟨huniq j, fun h => h ▸ hi⟩
  | succ t ih =>
    intro j
    rw [Nat.cast_succ, ← add_assoc]
    exact privileged_step_iff hm (one_ne_zero_of_two_le hK) ih (hstep t) j

/-! ### Convergence when `m ≤ K` -/

private lemma legit_of_const {n K : ℕ} {x : ZMod (n + 1) → ZMod K} (h : ∀ i, x i = x 0) :
    Legit x := by
  refine ⟨0, priv_zero.mpr (h (-1)).symm, fun j hj => ?_⟩
  by_contra hj0
  exact (priv_ne hj0).mp hj ((h j).trans (h (j - 1)).symm)

/-- For `K ≠ 0`, if the color `c` occupies an initial segment of the first configuration of an
infinite execution, the execution reaches a constant configuration. -/
private lemma exists_constant {n K : ℕ} [NeZero K] (run : ℕ → ZMod (n + 1) → ZMod K)
    (hstep : ∀ t, Step (run t) (run (t + 1))) {c : ZMod K} (hc : MarkerPrefix c (run 0)) :
    ∃ t, ∀ i, run t i = run t 0 := by
  by_contra hnone
  have hbound (t : ℕ) :
      MarkerPrefix c (run t) ∧ potential c (run t) + t ≤ potential c (run 0) := by
    induction t with
    | zero => exact ⟨hc, by omega⟩
    | succ t ih =>
      obtain ⟨hp, hlt⟩ := potential_step ih.1 (fun h => hnone ⟨t, h⟩) (hstep t)
      exact ⟨hp, by omega⟩
  have := (hbound (potential c (run 0) + 1)).2
  omega

/-- If machines `1, …, m` hold every color and there are at least `m` colors, these machines
hold pairwise distinct colors. -/
private lemma injOn_of_saturated {m K : ℕ} [NeZero K] (hmK : m ≤ K)
    {x : ZMod (m + 1) → ZMod K} (hsat : ∀ c, ∃ i, i ≠ 0 ∧ x i = c) {i j : ZMod (m + 1)}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : x i = x j) : i = j := by
  classical
  have hS : (Finset.univ.erase (0 : ZMod (m + 1))).card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have himage : (Finset.univ.erase (0 : ZMod (m + 1))).image x = Finset.univ := by
    refine Finset.eq_univ_of_forall fun c => ?_
    obtain ⟨k, hk, rfl⟩ := hsat c
    exact Finset.mem_image_of_mem x (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
  have hcard : ((Finset.univ.erase (0 : ZMod (m + 1))).image x).card =
      (Finset.univ.erase (0 : ZMod (m + 1))).card := by
    refine le_antisymm Finset.card_image_le ?_
    rw [himage, Finset.card_univ, ZMod.card, hS]
    exact hmK
  exact Finset.card_image_iff.mp hcard (by simpa using hi) (by simpa using hj) hij

/-- If machines other than `0` hold pairwise distinct colors, the move of a privileged machine
`i ≠ 0` leaves no machine other than `0` with the old color of `i`. -/
private lemma missing_of_copy {n K : ℕ} {x : ZMod (n + 1) → ZMod K} {i : ZMod (n + 1)}
    (hinj : ∀ a b, a ≠ 0 → b ≠ 0 → x a = x b → a = b) (hi : i ≠ 0) (hp : privileged x i) :
    ∀ j, j ≠ 0 → Function.update x i (moveVal x i) j ≠ x i := by
  intro j hj
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self, moveVal_ne hi]
    exact Ne.symm ((priv_ne hi).mp hp)
  · rw [Function.update_of_ne hji]
    exact fun h => hji (hinj j i hj hi h)

/-- On a ring of at least two machines, with `1 ≠ 0` modulo `K` and at least `m` colors, every
infinite execution reaches a configuration in which no machine other than `0` holds some
color. -/
private lemma exists_missing {m K : ℕ} [NeZero K] (hm : 1 ≤ m) (hK : (1 : ZMod K) ≠ 0)
    (hmK : m ≤ K) (ss : ℕ → ZMod (m + 1) → ZMod K) (hstep : ∀ t, Step (ss t) (ss (t + 1))) :
    ∃ t c, ∀ i, i ≠ 0 → ss t i ≠ c := by
  -- The configuration comes at time `0`, `1` or `2`.
  by_cases h0 : ∃ c, ∀ i, i ≠ 0 → ss 0 i ≠ c
  · exact ⟨0, h0⟩
  have hsat : ∀ c, ∃ i, i ≠ 0 ∧ ss 0 i = c := by
    intro c
    by_contra hc
    exact h0 ⟨c, fun i hi hic => hc ⟨i, hi, hic⟩⟩
  have hinj0 : ∀ a b, a ≠ 0 → b ≠ 0 → ss 0 a = ss 0 b → a = b :=
    fun a b ha hb hab => injOn_of_saturated hmK hsat ha hb hab
  obtain ⟨k, hk, hy⟩ : Step (ss 0) (ss 1) := hstep 0
  by_cases hk0 : k = 0
  · subst hk0
    have hagree : ∀ i, i ≠ 0 → ss 1 i = ss 0 i := fun i hi => by
      rw [hy, Function.update_of_ne hi]
    have hinj1 : ∀ a b, a ≠ 0 → b ≠ 0 → ss 1 a = ss 1 b → a = b := fun a b ha hb hab =>
      hinj0 a b ha hb (by rwa [hagree a ha, hagree b hb] at hab)
    obtain ⟨k', hk', hy'⟩ : Step (ss 1) (ss 2) := hstep 1
    have hk'0 : k' ≠ 0 := by
      rintro rfl
      rw [hy] at hk'
      exact not_privileged_update_self hm hK hk hk'
    exact ⟨2, ss 1 k', fun j hj => by rw [hy']; exact missing_of_copy hinj1 hk'0 hk' j hj⟩
  · exact ⟨1, ss 0 k, fun j hj => by rw [hy]; exact missing_of_copy hinj0 hk0 hk j hj⟩

/-- On a ring of `m + 1 ≥ 2` machines with `2 ≤ K` and `m ≤ K`, every infinite execution
reaches a legitimate configuration. -/
private lemma exists_legit {m K : ℕ} (hm : 1 ≤ m) (hK : 2 ≤ K) (hmK : m ≤ K)
    (ss : ℕ → ZMod (m + 1) → ZMod K) (hstep : ∀ t, Step (ss t) (ss (t + 1))) :
    ∃ t, Legit (ss t) := by
  have : NeZero K := ⟨by omega⟩
  obtain ⟨t₀, c, hc⟩ := exists_missing hm (one_ne_zero_of_two_le hK) hmK ss hstep
  obtain ⟨t, ht⟩ := exists_constant (fun t => ss (t₀ + t)) (fun t => hstep (t₀ + t))
    (c := c) (fun k hk h => absurd h (hc _ (cast_succ_ne_zero hk)))
  exact ⟨t₀ + t, legit_of_const ht⟩

/-! ### A periodic illegitimate execution when `K < m` -/

private lemma step_add_const {n K : ℕ} {x y : ZMod (n + 1) → ZMod K} (c : ZMod K)
    (h : Step x y) : Step (fun i => x i + c) (fun i => y i + c) := by
  obtain ⟨i, hp, rfl⟩ := h
  refine ⟨i, ?_, ?_⟩
  · by_cases hi : i = 0
    · subst hi
      exact priv_zero.mpr (by simp only [priv_zero.mp hp])
    · exact (priv_ne hi).mpr (by simpa using (priv_ne hi).mp hp)
  · funext j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, moveVal]
      split_ifs
      · exact add_right_comm _ _ _
      · rfl
    · simp only [Function.update_of_ne hj]

/-- A round of `n + 1` steps that adds one to every counter extends to an infinite execution
of period `K * (n + 1)`. -/
private lemma exists_periodic_of_round {n K : ℕ} (R : ℕ → ZMod (n + 1) → ZMod K)
    (hstep : ∀ s, s ≤ n → Step (R s) (R (s + 1))) (hend : ∀ i, R (n + 1) i = R 0 i + 1) :
    ∃ ss : ℕ → ZMod (n + 1) → ZMod K, ss 0 = R 0 ∧ Function.Periodic ss (K * (n + 1)) ∧
      ∀ t, Step (ss t) (ss (t + 1)) := by
  have hn : 0 < n + 1 := Nat.succ_pos n
  refine ⟨fun t i => R (t % (n + 1)) i + ((t / (n + 1) : ℕ) : ZMod K), ?_, fun t => ?_,
    fun t => ?_⟩
  · funext i
    simp
  · funext i
    simp only [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hn, Nat.cast_add,
      ZMod.natCast_self, add_zero]
  · have hlt := Nat.mod_lt t hn
    have hdiv := Nat.mod_add_div t (n + 1)
    have key : (fun i => R ((t + 1) % (n + 1)) i + (((t + 1) / (n + 1) : ℕ) : ZMod K)) =
        fun i => R (t % (n + 1) + 1) i + ((t / (n + 1) : ℕ) : ZMod K) := by
      rcases Nat.lt_or_ge (t % (n + 1) + 1) (n + 1) with h | h
      · obtain ⟨h1, h2⟩ := (Nat.div_mod_unique (a := t + 1) (d := t / (n + 1))
          (c := t % (n + 1) + 1) hn).mpr ⟨by omega, h⟩
        rw [h1, h2]
      · have heq : t % (n + 1) = n := by omega
        obtain ⟨h1, h2⟩ := (Nat.div_mod_unique (a := t + 1) (d := t / (n + 1) + 1) (c := 0)
          hn).mpr ⟨by rw [Nat.mul_add, Nat.mul_one]; omega, hn⟩
        funext i
        rw [h1, h2, heq, hend, Nat.cast_succ, add_assoc, add_comm 1]
    change Step (fun i => R (t % (n + 1)) i + ((t / (n + 1) : ℕ) : ZMod K))
      (fun i => R ((t + 1) % (n + 1)) i + (((t + 1) / (n + 1) : ℕ) : ZMod K))
    rw [key]
    exact step_add_const _ (hstep _ (by omega))

/-- Privilege of machine `0` in a configuration read off a function of the machine number. -/
private lemma privileged_vals_zero {m K : ℕ} {f : ℕ → ZMod K} :
    privileged (fun i : ZMod (m + 1) => f i.val) 0 ↔ f 0 = f m := by
  rw [priv_zero, ZMod.val_zero, ZMod.val_neg_one]

/-- Privilege of machine `q`, for `1 ≤ q ≤ m`, in a configuration read off a function of the
machine number. -/
private lemma privileged_vals_pos {m K q : ℕ} {f : ℕ → ZMod K} (hq : 1 ≤ q) (hqm : q ≤ m) :
    privileged (fun i : ZMod (m + 1) => f i.val) q ↔ f q ≠ f (q - 1) := by
  rw [priv_ne (cast_ne_zero_of_pos hq hqm), ZMod.val_natCast_of_lt (by omega),
    val_cast_sub_one hq hqm]

private lemma step_zero_of_vals {m K : ℕ} {f g : ℕ → ZMod K} (hf : f 0 = f m)
    (hg0 : g 0 = f 0 + 1) (hg : ∀ p, p ≤ m → p ≠ 0 → g p = f p) :
    Step (fun i : ZMod (m + 1) => f i.val) (fun i => g i.val) := by
  refine ⟨0, privileged_vals_zero.mpr hf, ?_⟩
  funext i
  by_cases hi : i = 0
  · subst hi
    rw [Function.update_self, moveVal_zero, ZMod.val_zero]
    exact hg0
  · rw [Function.update_of_ne hi]
    exact hg _ (Nat.lt_succ_iff.mp (ZMod.val_lt i)) fun h => hi ((ZMod.val_eq_zero i).mp h)

private lemma step_pos_of_vals {m K q : ℕ} {f g : ℕ → ZMod K} (hq : 1 ≤ q) (hqm : q ≤ m)
    (hf : f q ≠ f (q - 1)) (hgq : g q = f (q - 1)) (hg : ∀ p, p ≤ m → p ≠ q → g p = f p) :
    Step (fun i : ZMod (m + 1) => f i.val) (fun i => g i.val) := by
  have hq0 := cast_ne_zero_of_pos hq hqm
  refine ⟨q, (privileged_vals_pos hq hqm).mpr hf, ?_⟩
  funext i
  by_cases hi : i = q
  · subst hi
    rw [Function.update_self, moveVal_ne hq0, ZMod.val_natCast_of_lt (by omega),
      val_cast_sub_one hq hqm]
    exact hgq
  · rw [Function.update_of_ne hi]
    refine hg _ (Nat.lt_succ_iff.mp (ZMod.val_lt i)) fun h => hi ?_
    rw [← ZMod.natCast_zmod_val i, h]

-- Initial counters of the round: `0` on machines `0, …, m - K`, then `K - 1, K - 2, …, 0`.
private def cycleBase (m K p : ℕ) : ZMod K := ((min (m - p) K : ℕ) : ZMod K)

-- The move of the round at which machine `p` moves: machines `0, …, m - K - 1` first, in
-- increasing order, then machines `m, m - 1, …, m - K`.
private def cycleTime (m K p : ℕ) : ℕ := if p < m - K then p else m - K + (m - p)

-- Counters after `s` moves of the round: each machine that has moved has gained one.
private def cycleVal (m K s p : ℕ) : ZMod K :=
  cycleBase m K p + if cycleTime m K p < s then 1 else 0

private lemma cycleBase_zero {m K : ℕ} (hKm : K < m) : cycleBase m K 0 = cycleBase m K m := by
  rw [cycleBase, cycleBase, show min (m - 0) K = K by omega, show min (m - m) K = 0 by omega,
    ZMod.natCast_self, Nat.cast_zero]

private lemma cycleBase_pred_of_le {m K q : ℕ} (hq : q ≤ m - K) :
    cycleBase m K (q - 1) = cycleBase m K q := by
  rw [cycleBase, cycleBase, show min (m - (q - 1)) K = min (m - q) K by omega]

private lemma cycleBase_pred_of_lt {m K q : ℕ} (hq : m - K < q) (hqm : q ≤ m) :
    cycleBase m K (q - 1) = cycleBase m K q + 1 := by
  rw [cycleBase, cycleBase, show min (m - (q - 1)) K = min (m - q) K + 1 by omega,
    Nat.cast_succ]

private lemma cycleTime_le {m K p : ℕ} (hp : p ≤ m) : cycleTime m K p ≤ m := by
  unfold cycleTime
  split_ifs <;> omega

private lemma cycleTime_inj {m K p p' : ℕ} (hp : p ≤ m) (hp' : p' ≤ m)
    (h : cycleTime m K p = cycleTime m K p') : p = p' := by
  unfold cycleTime at h
  split_ifs at h <;> omega

private lemma exists_cycleTime_eq {m K s : ℕ} (hs : s ≤ m) :
    ∃ q, q ≤ m ∧ cycleTime m K q = s := by
  by_cases h : s < m - K
  · exact ⟨s, hs, by rw [cycleTime, ite_eq_left h]⟩
  · refine ⟨m - K + (m - s), by omega, ?_⟩
    rw [cycleTime, ite_eq_right (by omega)]
    omega

private lemma cycleVal_pred {m K s q : ℕ} (hq1 : 1 ≤ q) (hqm : q ≤ m)
    (hq : cycleTime m K q = s) : cycleVal m K s (q - 1) = cycleBase m K q + 1 := by
  rw [cycleVal]
  by_cases h : q ≤ m - K
  · have hlt : cycleTime m K (q - 1) < s := by
      rw [← hq]
      unfold cycleTime
      split_ifs <;> omega
    rw [ite_eq_left hlt, cycleBase_pred_of_le h]
  · have hge : ¬ cycleTime m K (q - 1) < s := by
      rw [← hq]
      unfold cycleTime
      split_ifs <;> omega
    rw [ite_eq_right hge, add_zero, cycleBase_pred_of_lt (by omega) hqm]

private lemma cycle_step {m K s : ℕ} (hK : 2 ≤ K) (hKm : K < m) (hs : s ≤ m) :
    Step (fun i : ZMod (m + 1) => cycleVal m K s i.val)
      (fun i => cycleVal m K (s + 1) i.val) := by
  have h1 : (1 : ZMod K) ≠ 0 := one_ne_zero_of_two_le hK
  obtain ⟨q, hqm, hq⟩ := exists_cycleTime_eq (K := K) hs
  have hother : ∀ p, p ≤ m → p ≠ q → cycleVal m K (s + 1) p = cycleVal m K s p := by
    intro p hp hpq
    have hne : cycleTime m K p ≠ s := fun h => hpq (cycleTime_inj hp hqm (h.trans hq.symm))
    unfold cycleVal
    by_cases hlt : cycleTime m K p < s
    · rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
    · rw [ite_eq_right hlt, ite_eq_right (show ¬ cycleTime m K p < s + 1 by omega)]
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · have hs0 : s = 0 := by
      rw [← hq, cycleTime, ite_eq_left (by omega)]
    subst hs0
    refine step_zero_of_vals ?_ ?_ hother
    · simp only [cycleVal, Nat.not_lt_zero, ite_false, add_zero]
      exact cycleBase_zero hKm
    · simp [cycleVal, hq]
  · refine step_pos_of_vals hq1 hqm ?_ ?_ hother
    · rw [cycleVal_pred hq1 hqm hq, cycleVal, hq, ite_eq_right (Nat.lt_irrefl s), add_zero]
      exact fun h => h1 (by simpa using h)
    · rw [cycleVal_pred hq1 hqm hq, cycleVal, hq, ite_eq_left (Nat.lt_succ_self s)]

private lemma cycleVal_end {m K p : ℕ} (hp : p ≤ m) :
    cycleVal m K (m + 1) p = cycleVal m K 0 p + 1 := by
  rw [cycleVal, cycleVal, ite_eq_left (Nat.lt_succ_of_le (cycleTime_le hp)),
    ite_eq_right (Nat.not_lt_zero _), add_zero]

private lemma not_legit_cycle {m K : ℕ} (hK : 2 ≤ K) (hKm : K < m) :
    ¬ Legit (fun i : ZMod (m + 1) => cycleVal m K 0 i.val) := by
  rintro ⟨i, -, huniq⟩
  have h1 : (1 : ZMod K) ≠ 0 := one_ne_zero_of_two_le hK
  have hv (p : ℕ) : cycleVal m K 0 p = cycleBase m K p := by
    rw [cycleVal, ite_eq_right (Nat.not_lt_zero _), add_zero]
  have hp0 : privileged (fun i : ZMod (m + 1) => cycleVal m K 0 i.val) 0 := by
    rw [privileged_vals_zero, hv, hv, cycleBase_zero hKm]
  have hpm : privileged (fun i : ZMod (m + 1) => cycleVal m K 0 i.val) m := by
    rw [privileged_vals_pos (by omega) le_rfl, hv, hv, cycleBase_pred_of_lt (by omega) le_rfl]
    exact fun h => h1 (by simpa using h)
  exact cast_ne_zero_of_pos (by omega) le_rfl ((huniq _ hpm).trans (huniq _ hp0).symm)

private lemma exists_nonstabilizing {m K : ℕ} (hK : 2 ≤ K) (hKm : K < m) :
    ∃ (ss : ℕ → (ZMod (m + 1) → ZMod K)) (p : ℕ),
      0 < p ∧ Function.Periodic ss p ∧
      (central_daemon_lts m K).OmegaExecution ss (Cslib.ωSequence.const ()) ∧
      ∀ t, ¬ Legit (ss t) := by
  obtain ⟨ss, h0, hper, hstep⟩ := exists_periodic_of_round (n := m) (K := K)
    (fun s i => cycleVal m K s i.val) (fun s hs => cycle_step hK hKm hs)
    (fun i => cycleVal_end (Nat.lt_succ_iff.mp (ZMod.val_lt i)))
  have hp : 0 < K * (m + 1) := Nat.mul_pos (by omega) (Nat.succ_pos m)
  refine ⟨ss, K * (m + 1), hp, hper, fun t => hstep t, fun t ht => ?_⟩
  have hall : ∀ u, t ≤ u → Legit (ss u) := by
    intro u htu
    induction u, htu using Nat.le_induction with
    | base => exact ht
    | succ u _ ih => exact legit_closed ih (hstep u)
  have hret : ss ((t + 1) * (K * (m + 1))) = ss 0 := by
    have h := hper.nat_mul_eq (t + 1)
    rwa [Nat.cast_id] at h
  have h := hall _ ((Nat.le_succ t).trans (Nat.le_mul_of_pos_right _ hp))
  rw [hret, h0] at h
  exact not_legit_cycle hK hKm h

/-- **Sharp central-daemon threshold for Dijkstra's token ring.** There are `m + 1 ≥ 2`
machines and `K ≥ 2` counter states. Every configuration has an outgoing step. With every
infinite execution admitted, closure, coverage and convergence to `Legit` hold exactly when
`m ≤ K`, or `K ≥ n - 1` for the actual machine count `n = m + 1`. In particular, for `m ≥ 2`
the boundary `K = m` stabilizes. Below the threshold there is a positive-period execution
consisting entirely of illegitimate configurations. From a legitimate configuration, the
unique privileged machine advances by one ring position at each step.

Sources: W. Fokkink, J.-H. Hoepman and J. Pang, *A Note on K-State Self-Stabilization in a
Ring with K = N*, Nordic Journal of Computing (2005), Theorem 1 and §4; E. W. Dijkstra,
*Self-stabilizing Systems in Spite of Distributed Control*, CACM (1974), and
*Self-stabilization in Spite of Distributed Control*, EWD391 (1973), p. 5. -/
public theorem self_stabilizing_iff_state_count_and_token_circulation
    (m K : ℕ) (hm : 1 ≤ m) (hK : 2 ≤ K) :
    (∀ x : ZMod (m + 1) → ZMod K, ∃ y, Step x y) ∧
    ((central_daemon_lts m K).SelfStabilizing Legit (fun _ _ ↦ True) ↔ m ≤ K) ∧
    (K < m → ∃ (ss : ℕ → (ZMod (m + 1) → ZMod K)) (p : ℕ),
      0 < p ∧ Function.Periodic ss p ∧
      (central_daemon_lts m K).OmegaExecution ss (Cslib.ωSequence.const ()) ∧
      ∀ t, ¬ Legit (ss t)) ∧
    (∀ ss : ℕ → (ZMod (m + 1) → ZMod K),
      (central_daemon_lts m K).OmegaExecution ss (Cslib.ωSequence.const ()) → Legit (ss 0) →
      ∃ i : ZMod (m + 1), ∀ (t : ℕ) (j : ZMod (m + 1)),
        privileged (ss t) j ↔ j = i + (t : ZMod (m + 1))) := by
  have hstep : ∀ x : ZMod (m + 1) → ZMod K, ∃ y, Step x y := by
    intro x
    obtain ⟨i, hi⟩ := exists_privileged x
    exact ⟨_, i, hi, rfl⟩
  refine ⟨hstep, ⟨fun hss => ?_, fun hmK => ?_⟩, fun hKm => exists_nonstabilizing hK hKm,
    fun ss hss h0 => privileged_iff_eq_add hm hK ss hss h0⟩
  · by_contra hlt
    obtain ⟨ss, p, -, -, hexec, hnot⟩ := exists_nonstabilizing hK (by omega : K < m)
    obtain ⟨t, ht⟩ := hss.2.2 _ _ hexec trivial
    exact hnot t ht
  · refine ⟨fun x _ y h hx => legit_closed hx h, fun s => ?_, fun ss _ hexec _ => ?_⟩
    · choose f hf using hstep
      refine ⟨⟨fun t => f^[t] s⟩, Cslib.ωSequence.const (), rfl, fun t => ?_, trivial⟩
      change Step (f^[t] s) (f^[t + 1] s)
      rw [Function.iterate_succ_apply']
      exact hf _
    · exact exists_legit hm hK hmK (fun t => ss t) hexec

end Cslib.Distributed.TokenRing
