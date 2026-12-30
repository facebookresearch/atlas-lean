/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Keeping the preferred of two answers, again and again

A model improves itself with preferences: it samples two independent answers, keeps the preferred
one, and is trained to imitate what was kept. With exact imitation, the policy `π` on a finite set
of answers becomes `π⁺(y) = 2 π(y) q_π(y)`, where `q_π(y) = ∑_z π(z) P(y, z)` is the probability
that `y` is preferred to a draw of `π`; this is a discrete replicator map. The preferences
satisfy `P(y, z) ≥ 0` and `P(y, z) + P(z, y) = 1`. Then:

* for a probability vector `π`, `π⁺` is a probability vector, and a draw of `π⁺` is preferred to an
  independent draw of `π` with probability `1/2 + 2 Var_π(q_π) ≥ 1/2`, with equality exactly when
  `q_π = 1/2` wherever `π > 0`;
* if an answer `c` is preferred to every other answer with probability at least `1/2 + δ`,
  `δ > -1/2`, and the starting probability vector charges `c`, the odds
  `(1 - π_T(c)) / π_T(c)` after `T` rounds are at most `(1 + 2 δ)^{-T}` times the starting
  odds, which therefore decrease geometrically when `δ > 0`;
* if `π*` is a von Neumann winner that charges every answer, then for every probability vector
  `π` that charges every answer, the relative entropy of `π*` to `π⁺` is at least that to `π`,
  with equality exactly when `q_π = 1/2` everywhere.

So a round never loses, on average, against the round before; the odds against a strict Condorcet
winner of positive initial probability decrease geometrically; and no round brings a policy of full
support closer in relative entropy to a von Neumann winner of full support.

## Statements

* `preferred_of_two_beats_previous`: one round.
* `preferred_of_two_condorcet_odds`: a Condorcet winner.
* `preferred_of_two_moves_away_from_winner`: a von Neumann winner of full support.

## References

* W. H. Sandholm, *Population Games and Evolutionary Dynamics*, MIT Press, 2010 (not read;
  unverified).
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteProbability

namespace Cslib.MachineLearning.PreferenceGame

variable {Y : Type*} [Fintype Y]

/-- **Law of the preferred of two answers.** For a finite set $Y$ of answers, an arbitrary real
matrix $P$ on $Y$ and a real vector $\pi$ on $Y$, set $\pi^+(y) = 2\pi(y) \sum_z \pi(z) P(y, z)$.
When $\pi$ is a probability vector, $P \ge 0$ and $P(y, z) + P(z, y) = 1$ for all $y, z$, it is the
law of the preferred of two independent draws of $\pi$.

Source: introduced here. The map is a discrete-time replicator map; replicator dynamics are a
subject of W. H. Sandholm, *Population Games and Evolutionary Dynamics*, MIT Press, 2010 (not read;
unverified). -/
noncomputable def preferredOfTwo (P : Y → Y → ℝ) (π : Y → ℝ) : Y → ℝ :=
  fun y ↦ 2 * π y * ∑ z, π z * P y z

/-! ### One round -/

-- The probability that a draw of `π` beats an independent draw of `π` is `1/2`:
-- `∑_y π(y) ∑_z π(z) P(y, z) = 1/2`.
private theorem sum_mul_winRate (P : Y → Y → ℝ) (hP : ∀ y z, P y z + P z y = 1) (π : Y → ℝ)
    (hπ1 : ∑ y, π y = 1) : ∑ y, π y * ∑ z, π z * P y z = 1 / 2 := by
  have hswap : ∑ y, π y * ∑ z, π z * P y z = ∑ y, π y * ∑ z, π z * P z y := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  have htwo : ∑ y, π y * ∑ z, π z * P y z + ∑ y, π y * ∑ z, π z * P z y = 1 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ y, (π y * ∑ z, π z * P y z + π y * ∑ z, π z * P z y)
        = ∑ y, π y * ∑ z, π z := Finset.sum_congr rfl fun y _ ↦ by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun z _ ↦ by rw [← mul_add, hP, mul_one]
      _ = 1 := by rw [← Finset.sum_mul, hπ1, one_mul]
  linarith

-- The new law is nonnegative.
private theorem preferredOfTwo_nonneg (P : Y → Y → ℝ) (hP0 : ∀ y z, 0 ≤ P y z) (π : Y → ℝ)
    (hπ0 : ∀ y, 0 ≤ π y) (y : Y) : 0 ≤ preferredOfTwo P π y :=
  mul_nonneg (mul_nonneg zero_le_two (hπ0 y))
    (Finset.sum_nonneg fun z _ ↦ mul_nonneg (hπ0 z) (hP0 y z))

-- The new law sums to `1`.
private theorem sum_preferredOfTwo (P : Y → Y → ℝ) (hP : ∀ y z, P y z + P z y = 1) (π : Y → ℝ)
    (hπ1 : ∑ y, π y = 1) : ∑ y, preferredOfTwo P π y = 1 := by
  have h := sum_mul_winRate P hP π hπ1
  simp only [preferredOfTwo, mul_assoc, ← Finset.mul_sum, h]
  norm_num

/-- **The preferred of two independent answers has a law that beats the policy with probability one
half plus twice a variance.** Let $Y$ be a finite set of answers and $P(y, z) \ge 0$ the probability
that $y$ is preferred to $z$, with $P(y, z) + P(z, y) = 1$ for all $y, z$. For a policy $\pi$ (a
probability vector on $Y$) let $q_\pi(y) = \sum_z \pi(z) P(y, z)$, the probability that $y$ is
preferred to a draw of $\pi$, and $\pi^+(y) = 2 \pi(y) q_\pi(y)$, the law of the preferred of two
independent draws of $\pi$. Let $\pi$ be a probability vector. Then:

1. $\pi^+(y) = \sum_z \pi(y) \pi(z) P(y, z) + \sum_z \pi(z) \pi(y) P(y, z)$ for every $y$: the
   probability that $y$ is drawn first and preferred, plus the probability that it is drawn second
   and preferred;
2. $\pi^+$ is a probability vector: $\pi^+ \ge 0$ and $\sum_y \pi^+(y) = 1$;
3. $\sum_y \pi(y) q_\pi(y) = 1/2$;
4. $\sum_y \pi^+(y) q_\pi(y) = 1/2 + 2 \sum_y \pi(y) (q_\pi(y) - 1/2)^2$: a draw of $\pi^+$ is
   preferred to an independent draw of $\pi$ with probability $1/2$ plus twice the variance of
   $q_\pi$ under $\pi$;
5. this probability equals $1/2$ if and only if $q_\pi(y) = 1/2$ for every $y$ with $\pi(y) > 0$.

Source: derived here. The map is a discrete-time replicator map; replicator dynamics are a subject
of W. H. Sandholm, *Population Games and Evolutionary Dynamics*, MIT Press, 2010 (not read;
unverified). -/
theorem preferred_of_two_beats_previous (P : Y → Y → ℝ) (hP0 : ∀ y z, 0 ≤ P y z)
    (hP : ∀ y z, P y z + P z y = 1) (π : Y → ℝ) (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) :
    let q : Y → ℝ := fun y ↦ ∑ z, π z * P y z
    (∀ y, ∑ z, π y * π z * P y z + ∑ z, π z * π y * P y z = preferredOfTwo P π y) ∧
    (∀ y, 0 ≤ preferredOfTwo P π y) ∧ ∑ y, preferredOfTwo P π y = 1 ∧
    expectation π q = 1 / 2 ∧
    expectation (preferredOfTwo P π) q = 1 / 2 + 2 * variance π q ∧
    (expectation (preferredOfTwo P π) q = 1 / 2 ↔ ∀ y, 0 < π y → q y = 1 / 2) := by
  intro q
  have hE : expectation π q = 1 / 2 := sum_mul_winRate P hP π hπ1
  -- `E_{π⁺} q = 2 E_π q²`.
  have hE2 : expectation (preferredOfTwo P π) q = 2 * expectation π fun y ↦ q y ^ 2 := by
    simp only [expectation, preferredOfTwo]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hvar : variance π q = expectation π (fun y ↦ q y ^ 2) - 1 / 4 := by
    rw [variance_eq_sub hπ1, hE]; norm_num
  have hval : expectation (preferredOfTwo P π) q = 1 / 2 + 2 * variance π q := by
    rw [hE2, hvar]; ring
  refine ⟨fun y ↦ ?_, preferredOfTwo_nonneg P hP0 π hπ0, sum_preferredOfTwo P hP π hπ1, hE,
    hval, ?_⟩
  · simp only [preferredOfTwo, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  · -- The variance is `∑ π (q - 1/2)²`, zero exactly when `q = 1/2` where `π > 0`.
    have hvar' : variance π q = ∑ y, π y * (q y - 1 / 2) ^ 2 := by
      rw [variance, hE]; rfl
    rw [hval, hvar']
    have hnn : ∀ y ∈ (univ : Finset Y), 0 ≤ π y * (q y - 1 / 2) ^ 2 := fun y _ ↦
      mul_nonneg (hπ0 y) (sq_nonneg _)
    constructor
    · intro h y hy
      have h0 : ∑ y, π y * (q y - 1 / 2) ^ 2 = 0 := by linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 y (mem_univ y)
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hy.ne'
      · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
        linarith
    · intro h
      have h0 : ∑ y, π y * (q y - 1 / 2) ^ 2 = 0 :=
        Finset.sum_eq_zero fun y _ ↦ by
          rcases (hπ0 y).lt_or_eq with hy | hy
          · rw [h y hy]; ring
          · rw [← hy]; ring
      rw [h0]; ring

/-! ### A Condorcet winner -/

-- One round raises the probability of an answer `c` that beats every other with probability
-- at least `1/2 + δ`: `π⁺(c) ≥ π(c) (1 + 2 δ (1 - π(c)))`.
private theorem condorcet_step (P : Y → Y → ℝ) (hP : ∀ y z, P y z + P z y = 1) (π : Y → ℝ)
    (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) (c : Y) {δ : ℝ}
    (hwin : ∀ z, z ≠ c → 1 / 2 + δ ≤ P c z) :
    π c * (1 + 2 * δ * (1 - π c)) ≤ preferredOfTwo P π c := by
  classical
  have hcc : P c c = 1 / 2 := by linarith [hP c c]
  have hq : 1 / 2 + δ - δ * π c ≤ ∑ z, π z * P c z := by
    calc 1 / 2 + δ - δ * π c
        = ∑ z, π z * (1 / 2 + δ - if z = c then δ else 0) := by
          rw [show (fun z ↦ π z * (1 / 2 + δ - if z = c then δ else 0)) =
            fun z ↦ π z * (1 / 2 + δ) - if z = c then π z * δ else 0 from funext fun z ↦ by
              split_ifs <;> ring]
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, Finset.sum_ite_eq']
          simp only [mem_univ, ↓reduceIte]
          ring
      _ ≤ ∑ z, π z * P c z := Finset.sum_le_sum fun z _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (hπ0 z)
          by_cases hz : z = c
          · subst hz; simp [hcc]
          · simp only [hz, ↓reduceIte, sub_zero]; exact hwin z hz
  have := mul_le_mul_of_nonneg_left hq (mul_nonneg zero_le_two (hπ0 c))
  simp only [preferredOfTwo]
  nlinarith

-- The odds against `c` shrink by the factor `1 + 2 δ` in one round.
private theorem odds_step {x y δ : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hδ : -(1 / 2) < δ)
    (hy : x * (1 + 2 * δ * (1 - x)) ≤ y) :
    0 < y ∧ (1 - y) / y ≤ (1 - x) / x / (1 + 2 * δ) := by
  have hm0 : 0 < 1 + 2 * δ * (1 - x) := by nlinarith
  have hm : 0 < x * (1 + 2 * δ * (1 - x)) := mul_pos hx0 hm0
  have hy0 : 0 < y := hm.trans_le hy
  have hd : 0 < 1 + 2 * δ := by linarith
  refine ⟨hy0, ?_⟩
  have h1 : (1 - y) / y ≤ (1 - x * (1 + 2 * δ * (1 - x))) / (x * (1 + 2 * δ * (1 - x))) := by
    rw [sub_div, sub_div, div_self hy0.ne', div_self hm.ne']
    exact sub_le_sub_right (one_div_le_one_div_of_le hm hy) 1
  refine h1.trans ?_
  rw [div_div, div_le_div_iff₀ hm (mul_pos hx0 hd)]
  have : 0 ≤ (1 - x) * x * (4 * δ ^ 2 * x) :=
    mul_nonneg (mul_nonneg (by linarith) hx0.le) (by positivity)
  nlinarith

-- The iterates stay probability vectors.
private theorem iterate_law (P : Y → Y → ℝ) (hP0 : ∀ y z, 0 ≤ P y z)
    (hP : ∀ y z, P y z + P z y = 1) (π₀ : Y → ℝ) (hπ0 : ∀ y, 0 ≤ π₀ y) (hπ1 : ∑ y, π₀ y = 1)
    (t : ℕ) : (∀ y, 0 ≤ (preferredOfTwo P)^[t] π₀ y) ∧ ∑ y, (preferredOfTwo P)^[t] π₀ y = 1 := by
  induction t with
  | zero => exact ⟨hπ0, hπ1⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨preferredOfTwo_nonneg P hP0 _ ih.1, sum_preferredOfTwo P hP _ ih.2⟩

/-- **If an answer has positive initial probability and beats every other answer with probability at
least $1/2 + \delta$ for $\delta > -1/2$, each round multiplies the odds against it by at most
$1/(1 + 2\delta)$.** Let $Y$ be a finite set of answers and $P(y, z) \ge 0$ the probability that $y$
is preferred to $z$, with $P(y, z) + P(z, y) = 1$ for all $y, z$. For a policy $\pi$ (a probability
vector on $Y$) let $q_\pi(y) = \sum_z \pi(z) P(y, z)$, the probability that $y$ is preferred to a
draw of $\pi$, and $\pi^+(y) = 2 \pi(y) q_\pi(y)$, the law of the preferred of two independent draws
of $\pi$. Let $\pi_0$ be a probability vector and $\pi_{t+1} = \pi_t^+$. Let $c$ be an answer with
$\pi_0(c) > 0$ and $\delta > -1/2$ such that $P(c, z) \ge 1/2 + \delta$ for every $z \ne c$. Then
for every $T$:

1. $\pi_T(c) > 0$;
2. $(1 - \pi_T(c)) / \pi_T(c) \le (1 + 2 \delta)^{-T} (1 - \pi_0(c)) / \pi_0(c)$.

Source: derived here. The map is a discrete-time replicator map; replicator dynamics are a subject
of W. H. Sandholm, *Population Games and Evolutionary Dynamics*, MIT Press, 2010 (not read;
unverified). -/
theorem preferred_of_two_condorcet_odds (P : Y → Y → ℝ) (hP0 : ∀ y z, 0 ≤ P y z)
    (hP : ∀ y z, P y z + P z y = 1) (π₀ : Y → ℝ) (hπ0 : ∀ y, 0 ≤ π₀ y) (hπ1 : ∑ y, π₀ y = 1)
    (c : Y) (hc : 0 < π₀ c) {δ : ℝ} (hδ : -(1 / 2) < δ) (hwin : ∀ z, z ≠ c → 1 / 2 + δ ≤ P c z)
    (T : ℕ) :
    0 < (preferredOfTwo P)^[T] π₀ c ∧
      (1 - (preferredOfTwo P)^[T] π₀ c) / (preferredOfTwo P)^[T] π₀ c ≤
        (1 - π₀ c) / π₀ c / (1 + 2 * δ) ^ T := by
  have hd : 0 < 1 + 2 * δ := by linarith
  induction T with
  | zero => simpa using hc
  | succ T ih =>
    obtain ⟨hpos, hodds⟩ := ih
    obtain ⟨hlaw0, hlaw1⟩ := iterate_law P hP0 hP π₀ hπ0 hπ1 T
    have hle1 : (preferredOfTwo P)^[T] π₀ c ≤ 1 :=
      (Finset.single_le_sum (fun y _ ↦ hlaw0 y) (mem_univ c)).trans_eq hlaw1
    have hstep := condorcet_step P hP _ hlaw0 hlaw1 c hwin
    rw [Function.iterate_succ_apply']
    obtain ⟨hy0, hy⟩ := odds_step hpos hle1 hδ hstep
    refine ⟨hy0, hy.trans ?_⟩
    rw [pow_succ, ← div_div]
    exact div_le_div_of_nonneg_right hodds hd.le

/-! ### A von Neumann winner of full support -/

-- A von Neumann winner `πs` of full support ties with every answer: `∑_z πs(z) P(z, y) = 1/2`.
private theorem vonNeumann_eq_half (P : Y → Y → ℝ) (hP : ∀ y z, P y z + P z y = 1)
    (πs : Y → ℝ) (hs : ∀ y, 0 < πs y) (hs1 : ∑ y, πs y = 1)
    (hvn : ∀ y, 1 / 2 ≤ ∑ z, πs z * P z y) (y : Y) : ∑ z, πs z * P z y = 1 / 2 := by
  have htot : ∑ y, πs y * ∑ z, πs z * P z y = 1 / 2 := by
    have h := sum_mul_winRate P hP πs hs1
    rw [← h]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring
  have hnn : ∀ w ∈ (univ : Finset Y), 0 ≤ πs w * (∑ z, πs z * P z w - 1 / 2) := fun w _ ↦
    mul_nonneg (hs w).le (by linarith [hvn w])
  have h0 : ∑ w, πs w * (∑ z, πs z * P z w - 1 / 2) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs1, htot]
    ring
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 y (mem_univ y)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (hs y).ne'
  · linarith

/-- **One round never brings a policy of full support closer, in relative entropy, to a von Neumann
winner of full support.** Let $Y$ be a finite set of answers and $P(y, z) \ge 0$ the probability
that $y$ is preferred to $z$, with $P(y, z) + P(z, y) = 1$ for all $y, z$. For a policy $\pi$ (a
probability vector on $Y$) let $q_\pi(y) = \sum_z \pi(z) P(y, z)$, the probability that $y$ is
preferred to a draw of $\pi$, and $\pi^+(y) = 2 \pi(y) q_\pi(y)$, the law of the preferred of two
independent draws of $\pi$. Let $\pi^*$ be a probability vector with $\pi^*(y) > 0$ for every $y$
that is a von Neumann winner: $\sum_z \pi^*(z) P(z, y) \ge 1/2$ for every $y$. Let $\pi$ be a
probability vector with $\pi(y) > 0$ for every $y$, and
$\mathrm{KL}(\pi^* \| \rho) = \sum_y \pi^*(y) \log(\pi^*(y) / \rho(y))$. Then:

1. $\mathrm{KL}(\pi^* \| \pi) \le \mathrm{KL}(\pi^* \| \pi^+)$;
2. equality holds if and only if $q_\pi(y) = 1/2$ for every $y$.

Source: derived here. The map is a discrete-time replicator map; replicator dynamics are a subject
of W. H. Sandholm, *Population Games and Evolutionary Dynamics*, MIT Press, 2010 (not read;
unverified). -/
theorem preferred_of_two_moves_away_from_winner (P : Y → Y → ℝ) (hP0 : ∀ y z, 0 ≤ P y z)
    (hP : ∀ y z, P y z + P z y = 1) (π πs : Y → ℝ) (hπ : ∀ y, 0 < π y) (hπ1 : ∑ y, π y = 1)
    (hs : ∀ y, 0 < πs y) (hs1 : ∑ y, πs y = 1) (hvn : ∀ y, 1 / 2 ≤ ∑ z, πs z * P z y) :
    ∑ y, πs y * Real.log (πs y / π y) ≤
        ∑ y, πs y * Real.log (πs y / preferredOfTwo P π y) ∧
      (∑ y, πs y * Real.log (πs y / preferredOfTwo P π y) =
          ∑ y, πs y * Real.log (πs y / π y) ↔ ∀ y, ∑ z, π z * P y z = 1 / 2) := by
  set q : Y → ℝ := fun y ↦ ∑ z, π z * P y z with hqdef
  -- `q(y) ≥ π(y) P(y, y) = π(y) / 2 > 0`.
  have hq : ∀ y, 0 < q y := fun y ↦ by
    have hyy : P y y = 1 / 2 := by linarith [hP y y]
    have : π y * P y y ≤ q y :=
      Finset.single_le_sum (f := fun z ↦ π z * P y z)
        (fun z _ ↦ mul_nonneg (hπ z).le (hP0 y z)) (mem_univ y)
    rw [hyy] at this
    linarith [hπ y]
  -- `∑_y πs(y) q(y) = 1/2`.
  have hsq : ∑ y, πs y * q y = 1 / 2 := by
    calc ∑ y, πs y * q y = ∑ z, π z * ∑ y, πs y * P y z := by
          simp only [hqdef, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ z, π z * (1 / 2) := Finset.sum_congr rfl fun z _ ↦ by
          rw [vonNeumann_eq_half P hP πs hs hs1 hvn z]
      _ = 1 / 2 := by rw [← Finset.sum_mul, hπ1, one_mul]
  -- `KL(πs ‖ π⁺) = KL(πs ‖ π) - ∑_y πs(y) log (2 q(y))`.
  have hsplit : ∑ y, πs y * Real.log (πs y / preferredOfTwo P π y) =
      ∑ y, πs y * Real.log (πs y / π y) - ∑ y, πs y * Real.log (2 * q y) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have h1 : preferredOfTwo P π y = π y * (2 * q y) := by
      simp only [preferredOfTwo, hqdef]; ring
    rw [h1, ← div_div, Real.log_div (div_pos (hs y) (hπ y)).ne' (by linarith [hq y])]
    ring
  -- `log x ≤ x - 1`, with equality only at `x = 1`.
  have hgap : ∀ y, 0 ≤ πs y * ((2 * q y - 1) - Real.log (2 * q y)) := fun y ↦
    mul_nonneg (hs y).le (by linarith [Real.log_le_sub_one_of_pos (by linarith [hq y] :
      0 < 2 * q y)])
  have hsum : ∑ y, πs y * ((2 * q y - 1) - Real.log (2 * q y)) =
      -∑ y, πs y * Real.log (2 * q y) := by
    have : ∑ y, πs y * (2 * q y - 1) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hs1]
      rw [show ∑ y, πs y * (2 * q y) = 2 * ∑ y, πs y * q y by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring, hsq]
      norm_num
    rw [show (fun y ↦ πs y * ((2 * q y - 1) - Real.log (2 * q y))) =
      fun y ↦ πs y * (2 * q y - 1) - πs y * Real.log (2 * q y) from funext fun y ↦ by ring,
      Finset.sum_sub_distrib, this, zero_sub]
  have hnonneg : 0 ≤ -∑ y, πs y * Real.log (2 * q y) := by
    rw [← hsum]; exact Finset.sum_nonneg fun y _ ↦ hgap y
  refine ⟨by rw [hsplit]; linarith, ?_⟩
  rw [hsplit]
  constructor
  · intro h y
    have h0 : ∑ y, πs y * ((2 * q y - 1) - Real.log (2 * q y)) = 0 := by rw [hsum]; linarith
    have hy := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hgap y).1 h0 y (mem_univ y)
    rcases mul_eq_zero.1 hy with h1 | h1
    · exact absurd h1 (hs y).ne'
    · by_contra hne
      have hx : 2 * q y ≠ 1 := fun h2 ↦ hne (by simp only [hqdef] at h2 ⊢; linarith)
      have := Real.log_lt_sub_one_of_pos (by linarith [hq y] : 0 < 2 * q y) hx
      linarith
  · intro h
    have : ∑ y, πs y * Real.log (2 * q y) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ by
        have : 2 * q y = 1 := by simp only [hqdef]; linarith [h y]
        rw [this, Real.log_one, mul_zero]
    rw [this, sub_zero]

end Cslib.MachineLearning.PreferenceGame
