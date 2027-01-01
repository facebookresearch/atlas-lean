/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Learners in the traveller's dilemma

Two travellers each claim an integer between $L$ and $H$, with $L \le H$. Both receive the lower
claim; the traveller with the lower claim receives $R$ more and the other $R$ less, and equal claims
are paid as they are. Can a mediator, or travellers who learn without regret, obtain more than the
lowest claim?

* `payoff`: the payoff $u(x, y)$ of the claim $x$ against the claim $y$.
* `cost`: minus the payoff of a traveller, the form in which equilibria and regrets are written.
* `isCorrelatedEq_iff_and_isPureNash`: for $L \le H$ and real $R > 1$ every correlated equilibrium
  is the point mass at $(L, L)$; for $L \le H$ and real $R \le 1$ the pair $(H, H)$ is a pure Nash
  equilibrium.
* `sum_mul_min_le`: for $R = 2$ and $H \ge L + 1$, every coarse correlated $\varepsilon$-equilibrium
  has mean lower claim at most $H - 2/3 + 2\varepsilon/3$.
* `isCoarseCorrelatedEq_extremal`: for $R = 2$ and $H \ge L + 2$, the law with mass $1/3$ on
  $(H - 2, H - 2)$ and $2/3$ on $(H, H)$ is a coarse correlated equilibrium with $\varepsilon = 0$
  and mean payoff $H - 2/3$ for each traveller.
* `average_min_le_and_three_rounds`: for $R = 2$, $T \ge 1$ rounds with regrets at most
  $\varepsilon T$ against every fixed claim have mean lower claim at most
  $H - 2/3 + 2\varepsilon/3$ if $H \ge L + 1$, and the three rounds $(H - 2, H - 2)$, $(H, H)$,
  $(H, H)$ have regrets at most $0$ and mean lower claim $H - 2/3$ if $H \ge L + 2$.
* `eq_of_condRegret_nonpos`: for $L \le H$ and real $R > 1$, $T \ge 1$ rounds whose conditional
  regrets are at most $0$ are all $(L, L)$.

**Reading.** The payoffs of the two travellers add up to twice the lower claim. With claims from $2$
to $100$ and $R = 2$, every correlated equilibrium pays $2$, the largest mean lower claim among
coarse correlated equilibria is $99 + 1/3$, and three rounds with external regrets at most $0$ reach
it. Travellers whose external regrets are at most $0$ may thus stay near the top claim, while for
$R > 1$ travellers whose conditional regrets over $T \ge 1$ rounds are at most $0$ claim the lowest
value in every round.

## References

* K. Basu, *The traveler's dilemma: paradoxes of rationality in game theory*, Amer. Econ. Rev.
  84(2) (1994).
-/

@[expose] public section

open Finset
open MathlibExt.GameTheory.NoRegretDynamics MathlibExt.GameTheory.CorrelatedEquilibrium
open MathlibExt.GameTheory.PotentialGame (IsPureNash)

namespace MathlibExt.GameTheory.TravellersDilemma

/-- **Payoff in the traveller's dilemma.** A traveller who claims the integer $x$ while the other
claims $y$ receives $x + R$ if $x < y$, $x$ if $x = y$ and $y - R$ if $x > y$: the lower claim,
with the reward $R$ for the lower claim and the penalty $R$ for the higher one.

Source: in substance K. Basu, *The traveler's dilemma: paradoxes of rationality in game theory*,
Amer. Econ. Rev. 84(2) (1994); written here for integer claims and a real reward $R$. -/
def payoff (R : ℝ) (x y : ℤ) : ℝ :=
  if x < y then (x : ℝ) + R else if x = y then (x : ℝ) else (y : ℝ) - R

/-- **Cost of a traveller.** With claims in $\{L, \dots, H\}$, the cost of traveller $j$ at the pair
of claims $s$ is minus its payoff against the claim of the other traveller.

Source: introduced here as notation. -/
def cost (L H : ℤ) (R : ℝ) (j : Bool) (s : Bool → Icc L H) : ℝ :=
  -payoff R (s j) (s (!j))

/-! ### Elementary facts -/

-- The payoff of the lower claim.
private theorem payoff_of_lt {R : ℝ} {x y : ℤ} (h : x < y) : payoff R x y = x + R := by
  simp [payoff, h]

-- The payoff of equal claims.
private theorem payoff_self (R : ℝ) (x : ℤ) : payoff R x x = x := by
  simp [payoff]

-- The payoff of the higher claim.
private theorem payoff_of_gt {R : ℝ} {x y : ℤ} (h : y < x) : payoff R x y = y - R := by
  simp [payoff, not_lt.2 h.le, h.ne']

-- The integer payoff for the reward `2`.
private def payoffInt (x y : ℤ) : ℤ := if x < y then x + 2 else if x = y then x else y - 2

-- The payoff for the reward `2` is the integer payoff.
private theorem payoff_two (x y : ℤ) : payoff 2 x y = (payoffInt x y : ℝ) := by
  unfold payoff payoffInt
  split_ifs <;> push_cast <;> ring

-- The gain of traveller `j` told to claim `a` who claims `b` instead.
private theorem switchGain_eq {L H : ℤ} (R : ℝ) (j : Bool) (a b : Icc L H)
    (s : Bool → Icc L H) :
    switchGain (cost L H R) j a b s =
      if s j = a then payoff R b (s (!j)) - payoff R a (s (!j)) else 0 := by
  unfold switchGain cost
  have hne : (!j) ≠ j := Bool.not_ne_self j
  split_ifs with h
  · rw [Function.update_self, Function.update_of_ne hne, h]
    ring
  · rfl

-- The cost of traveller `j` after it alone changes its claim to `b`.
private theorem cost_update {L H : ℤ} (R : ℝ) (j : Bool) (b : Icc L H) (s : Bool → Icc L H) :
    cost L H R j (Function.update s j b) = -payoff R b (s (!j)) := by
  unfold cost
  rw [Function.update_self, Function.update_of_ne (Bool.not_ne_self j)]

/-! ### Correlated equilibria -/

-- A sum of nonnegative terms with one positive term is positive.
private theorem sum_pos_of {L H : ℤ} {f : (Bool → Icc L H) → ℝ} (hf : ∀ s, 0 ≤ f s)
    {s₀ : Bool → Icc L H} (h₀ : 0 < f s₀) : 0 < ∑ s, f s :=
  lt_of_lt_of_le h₀ (single_le_sum (fun s _ => hf s) (mem_univ s₀))

/-- **In the traveller's dilemma with integer claims in $\{L, \dots, H\}$, $L \le H$, and a real
reward $R$: for $R > 1$ every correlated equilibrium is the point mass at $(L, L)$, and for
$R \le 1$ the pair $(H, H)$ is a pure Nash equilibrium.** Let $u(x, y)$ be the payoff of the claim
$x$ against the claim $y$.

1. If $R > 1$, a law $\psi$ on pairs of claims is a correlated equilibrium, no traveller lowering
   its mean cost by claiming $b$ whenever it is told to claim $a$, for any claims $a$ and $b$, if
   and only if $\psi$ is the point mass at $(L, L)$.
2. If $R \le 1$, no traveller gains by changing its claim alone at $(H, H)$.

Source: derived here; the undercutting argument is that of K. Basu, *The traveler's dilemma:
paradoxes of rationality in game theory*, Amer. Econ. Rev. 84(2) (1994) for Nash equilibria, in
substance. -/
theorem isCorrelatedEq_iff_and_isPureNash {L H : ℤ} (hLH : L ≤ H) (R : ℝ) :
    (1 < R → ∀ ψ : (Bool → Icc L H) → ℝ, IsCorrelatedEq (cost L H R) ψ 0 ↔
      ψ = fun s => if s = (fun _ => ⟨L, left_mem_Icc.2 hLH⟩) then 1 else 0) ∧
    (R ≤ 1 → IsPureNash (cost L H R) (fun _ => ⟨H, right_mem_Icc.2 hLH⟩)) := by
  set sL : Bool → Icc L H := fun _ => ⟨L, left_mem_Icc.2 hLH⟩ with hsL
  refine ⟨fun hR ψ => ⟨fun hψ => ?_, fun hψ => ?_⟩, fun hR j b => ?_⟩
  · obtain ⟨⟨hnn, hsum⟩, hce⟩ := hψ
    -- the support of `ψ`
    set supp := univ.filter (fun s => ψ s ≠ 0) with hsupp
    have hne : supp.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have : ∑ s, ψ s = 0 := sum_eq_zero fun s _ => by
        by_contra hs
        have : s ∈ supp := mem_filter.2 ⟨mem_univ s, hs⟩
        rw [h] at this
        exact absurd this (notMem_empty s)
      linarith
    -- the highest claim `h` in the support
    set top : (Bool → Icc L H) → ℤ := fun s => max (s false : ℤ) (s true) with htop
    set h := supp.sup' hne top with hh
    have hle_top : ∀ s ∈ supp, ∀ k, (s k : ℤ) ≤ h := fun s hs k => by
      have := le_sup' top hs
      cases k
      · exact (le_max_left _ _).trans this
      · exact (le_max_right _ _).trans this
    have hLh : L ≤ h := by
      obtain ⟨s, hs⟩ := hne
      exact (mem_Icc.1 (s false).2).1.trans (hle_top s hs false)
    have hhL : h = L := by
      by_contra hhL
      obtain ⟨s₀, hs₀, htop₀⟩ := exists_mem_eq_sup' hne top
      -- a traveller `j` claims `h` at `s₀`
      obtain ⟨j, hj⟩ : ∃ j, (s₀ j : ℤ) = h := by
        rcases max_choice (s₀ false : ℤ) (s₀ true) with e | e
        · exact ⟨false, by rw [hh, htop₀]; exact e.symm⟩
        · exact ⟨true, by rw [hh, htop₀]; exact e.symm⟩
      set a := s₀ j with ha
      set supp' := supp.filter (fun s => s j = a) with hsupp'
      have hne' : supp'.Nonempty := ⟨s₀, mem_filter.2 ⟨hs₀, rfl⟩⟩
      set m := supp'.sup' hne' (fun s => (s (!j) : ℤ)) with hm
      obtain ⟨s₁, hs₁, hm₁⟩ := exists_mem_eq_sup' hne' (fun s => (s (!j) : ℤ))
      have hs₁' := mem_filter.1 hs₁
      have hm₁' : (s₁ (!j) : ℤ) = m := hm₁.symm
      have hmh : m ≤ h := by rw [← hm₁']; exact hle_top s₁ hs₁'.1 (!j)
      have hle_m : ∀ s ∈ supp', (s (!j) : ℤ) ≤ m := fun s hs => le_sup' (fun s => (s (!j) : ℤ)) hs
      rcases hmh.lt_or_eq with hlt | heq
      · -- the traveller told `h` gains by claiming `m`
        have hce' := hce j a (s₁ (!j))
        refine absurd hce' (not_le.2 (sum_pos_of (s₀ := s₁) (fun s => ?_) ?_))
        · rw [switchGain_eq]
          by_cases hs : ψ s = 0
          · rw [hs, zero_mul]
          split_ifs with hsa
          · have hsm : (s (!j) : ℤ) ≤ m :=
              hle_m s (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ s, hs⟩, hsa⟩)
            have hsh : (s (!j) : ℤ) < (a : ℤ) := by rw [ha, hj]; omega
            rw [payoff_of_gt hsh]
            rcases hsm.lt_or_eq with h1 | h1
            · rw [payoff_of_gt (show (s (!j) : ℤ) < (s₁ (!j) : ℤ) by rw [hm₁']; exact h1)]
              simp
            · rw [show (s₁ (!j) : ℤ) = (s (!j) : ℤ) by rw [hm₁', h1], payoff_self]
              exact mul_nonneg (hnn s) (by linarith)
          · rw [mul_zero]
        · rw [switchGain_eq, ite_eq_left hs₁'.2]
          have hsh : (s₁ (!j) : ℤ) < (a : ℤ) := by rw [ha, hj, hm₁']; exact hlt
          rw [payoff_self, payoff_of_gt hsh]
          exact mul_pos (lt_of_le_of_ne (hnn s₁) (Ne.symm (mem_filter.1 hs₁'.1).2))
            (by linarith)
      · -- the traveller told `h` gains by claiming `h - 1`
        have hLh' : L < h := lt_of_le_of_ne hLh (Ne.symm hhL)
        set b : Icc L H := ⟨h - 1, mem_Icc.2 ⟨by omega, by
          have := (mem_Icc.1 a.2).2; rw [ha, hj] at this; omega⟩⟩ with hb
        have hbv : (b : ℤ) = h - 1 := rfl
        have hce' := hce j a b
        refine absurd hce' (not_le.2 (sum_pos_of (s₀ := s₁) (fun s => ?_) ?_))
        · rw [switchGain_eq]
          by_cases hs : ψ s = 0
          · rw [hs, zero_mul]
          split_ifs with hsa
          · have hsh : (s (!j) : ℤ) ≤ h := hle_top s (mem_filter.2 ⟨mem_univ s, hs⟩) (!j)
            refine mul_nonneg (hnn s) ?_
            have hav : (a : ℤ) = h := by rw [ha, hj]
            rcases lt_trichotomy (s (!j) : ℤ) (h - 1) with h1 | h1 | h1
            · rw [payoff_of_gt (by rw [hbv]; exact h1), payoff_of_gt (by rw [hav]; omega)]
              simp
            · rw [show (b : ℤ) = s (!j) by rw [hbv, h1], payoff_self,
                payoff_of_gt (by rw [hav]; omega)]
              linarith
            · have h2 : (s (!j) : ℤ) = h := by omega
              rw [payoff_of_lt (by rw [hbv, h2]; omega), show (a : ℤ) = s (!j) by rw [hav, h2],
                payoff_self, hbv, h2]
              push_cast
              linarith
          · rw [mul_zero]
        · rw [switchGain_eq, ite_eq_left hs₁'.2]
          have h2 : (s₁ (!j) : ℤ) = h := by rw [hm₁', heq]
          have hav : (a : ℤ) = h := by rw [ha, hj]
          rw [payoff_of_lt (by rw [hbv, h2]; omega), show (a : ℤ) = s₁ (!j) by rw [hav, h2],
            payoff_self, hbv, h2]
          push_cast
          exact mul_pos (lt_of_le_of_ne (hnn s₁) (Ne.symm (mem_filter.1 hs₁'.1).2))
            (by linarith)
    -- every profile of the support is `(L, L)`
    have hsupp_eq : ∀ s, ψ s ≠ 0 → s = sL := fun s hs => by
      have hs' : s ∈ supp := mem_filter.2 ⟨mem_univ s, hs⟩
      funext k
      apply Subtype.ext
      have h1 := hle_top s hs' k
      have h2 := (mem_Icc.1 (s k).2).1
      rw [hsL]
      change (s k : ℤ) = L
      omega
    have hzero : ∀ s, s ≠ sL → ψ s = 0 := fun s hs => by
      by_contra h'
      exact hs (hsupp_eq s h')
    have hone : ψ sL = 1 := by
      rw [← hsum, sum_eq_single sL (fun s _ hs => hzero s hs) (fun h' => absurd (mem_univ _) h')]
    funext s
    split_ifs with hs
    · rw [hs, hone]
    · exact hzero s hs
  · -- the pair `(L, L)` is a pure Nash equilibrium
    rw [hψ]
    refine isCorrelatedEq_dirac fun j b => ?_
    rw [cost_update]
    unfold cost
    simp only [hsL]
    rw [payoff_self]
    rcases (mem_Icc.1 b.2).1.lt_or_eq with h1 | h1
    · rw [payoff_of_gt h1]
      linarith
    · rw [← h1, payoff_self]
  · -- `(H, H)` is a pure Nash equilibrium for `R ≤ 1`
    rw [cost_update]
    unfold cost
    simp only
    rw [payoff_self]
    rcases (mem_Icc.1 b.2).2.lt_or_eq with h1 | h1
    · rw [payoff_of_lt h1]
      have : ((b : ℤ) : ℝ) ≤ (H : ℝ) - 1 := by
        have : (b : ℤ) ≤ H - 1 := by omega
        exact_mod_cast this
      linarith
    · rw [h1, payoff_self]

/-! ### Coarse correlated equilibria with the reward `2` -/

-- The pointwise certificate: the lower claim minus `H - 2/3` is at most `2/3` of the gain of
-- traveller `false` from claiming `H - 1`.
private theorem certificate {H x y : ℤ} (hx : x ≤ H) (hy : y ≤ H) :
    ((min x y : ℤ) : ℝ) - (H - 2 / 3) ≤ 2 / 3 * (payoff 2 (H - 1) y - payoff 2 x y) := by
  rw [payoff_two, payoff_two]
  have key : 3 * min x y - 3 * H + 2 ≤ 2 * (payoffInt (H - 1) y - payoffInt x y) := by
    unfold payoffInt
    split_ifs <;> omega
  have key' : ((3 * min x y - 3 * H + 2 : ℤ) : ℝ) ≤
      ((2 * (payoffInt (H - 1) y - payoffInt x y) : ℤ) : ℝ) := by exact_mod_cast key
  push_cast at key' ⊢
  linarith

/-- **In the traveller's dilemma with integer claims in $\{L, \dots, H\}$, $H \ge L + 1$, and the
reward $2$, every coarse correlated $\varepsilon$-equilibrium has mean lower claim at most
$H - 2/3 + 2\varepsilon/3$, for every real $\varepsilon$.** Let $\mu$ be a law on pairs of claims
$(x_0, x_1)$ such that no traveller lowers its mean cost by more than $\varepsilon$ by claiming a
fixed value instead. Then $\mathbb{E}_\mu \min(x_0, x_1) \le H - 2/3 + 2\varepsilon/3$.

Source: derived here. -/
theorem sum_mul_min_le {L H : ℤ} (hLH : L + 1 ≤ H) {μ : (Bool → Icc L H) → ℝ} {ε : ℝ}
    (h : IsCoarseCorrelatedEq (cost L H 2) μ ε) :
    ∑ s, μ s * ((min (s false : ℤ) (s true) : ℤ) : ℝ) ≤ H - 2 / 3 + 2 * ε / 3 := by
  obtain ⟨⟨hnn, hsum⟩, hcce⟩ := h
  set b : Icc L H := ⟨H - 1, mem_Icc.2 ⟨by omega, by omega⟩⟩ with hb
  have hdev := hcce false b
  simp only [cost_update] at hdev
  unfold cost at hdev
  simp only [Bool.not_false] at hdev
  have hcert : ∀ s : Bool → Icc L H,
      μ s * ((min (s false : ℤ) (s true) : ℤ) : ℝ) ≤ μ s * (H - 2 / 3) +
        2 / 3 * (μ s * -payoff 2 (s false) (s true) - μ s * -payoff 2 b (s true)) := by
    intro s
    have := certificate (H := H) (x := s false) (y := s true) (mem_Icc.1 (s false).2).2
      (mem_Icc.1 (s true).2).2
    have hbv : ((b : ℤ)) = H - 1 := rfl
    rw [hbv]
    nlinarith [hnn s]
  calc ∑ s, μ s * ((min (s false : ℤ) (s true) : ℤ) : ℝ)
      ≤ ∑ s, (μ s * (H - 2 / 3) +
          2 / 3 * (μ s * -payoff 2 (s false) (s true) - μ s * -payoff 2 b (s true))) :=
        sum_le_sum fun s _ => hcert s
    _ = (∑ s, μ s) * (H - 2 / 3) + 2 / 3 * (∑ s, μ s * -payoff 2 (s false) (s true) -
          ∑ s, μ s * -payoff 2 b (s true)) := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← sum_sub_distrib]
    _ ≤ H - 2 / 3 + 2 * ε / 3 := by
        rw [hsum]
        linarith

-- Sums against the point mass at the profile in which both claim `c`.
private theorem sum_ite_mul {L H c : ℤ} (hc : c ∈ Icc L H) (a : ℝ) (g : (Bool → Icc L H) → ℝ) :
    ∑ s, (if ∀ k, (s k : ℤ) = c then a else 0) * g s = a * g (fun _ => ⟨c, hc⟩) := by
  rw [sum_eq_single (fun _ => ⟨c, hc⟩)]
  · rw [ite_eq_left (fun _ => rfl)]
  · intro s _ hs
    rw [ite_eq_right (fun h => absurd (funext fun k => Subtype.ext (h k)) hs), zero_mul]
  · intro h
    exact absurd (mem_univ _) h

-- The integer comparison behind the extremal law.
private theorem extremal_dev {H a : ℤ} (ha : a ≤ H) :
    1 / 3 * payoff 2 a (H - 2) + 2 / 3 * payoff 2 a H ≤ H - 2 / 3 := by
  rw [payoff_two, payoff_two]
  have key : payoffInt a (H - 2) + 2 * payoffInt a H ≤ 3 * H - 2 := by
    unfold payoffInt
    split_ifs <;> omega
  have key' : ((payoffInt a (H - 2) + 2 * payoffInt a H : ℤ) : ℝ) ≤ ((3 * H - 2 : ℤ) : ℝ) := by
    exact_mod_cast key
  push_cast at key'
  linarith

/-- **In the traveller's dilemma with integer claims in $\{L, \dots, H\}$, $H \ge L + 2$, and reward
$2$, the law with mass $1/3$ on $(H - 2, H - 2)$ and $2/3$ on $(H, H)$ is a coarse correlated
equilibrium with $\varepsilon = 0$ and mean payoff $H - 2/3$ for each traveller.** For this law
$\mu$:

1. no traveller lowers its mean cost by claiming a fixed value instead;
2. the mean lower claim is $H - 2/3$;
3. the mean payoff of each traveller is $H - 2/3$.

Source: derived here. -/
theorem isCoarseCorrelatedEq_extremal {L H : ℤ} (hLH : L + 2 ≤ H) :
    IsCoarseCorrelatedEq (cost L H 2) (fun s =>
      (if ∀ k, (s k : ℤ) = H - 2 then 1 / 3 else 0) + (if ∀ k, (s k : ℤ) = H then 2 / 3 else 0))
      0 ∧
    ∑ s : Bool → Icc L H, ((if ∀ k, (s k : ℤ) = H - 2 then 1 / 3 else 0) +
      (if ∀ k, (s k : ℤ) = H then 2 / 3 else 0)) * ((min (s false : ℤ) (s true) : ℤ) : ℝ) =
      H - 2 / 3 ∧
    ∀ j, ∑ s : Bool → Icc L H, ((if ∀ k, (s k : ℤ) = H - 2 then 1 / 3 else 0) +
      (if ∀ k, (s k : ℤ) = H then 2 / 3 else 0)) * payoff 2 (s j) (s (!j)) = H - 2 / 3 := by
  have h1 : H - 2 ∈ Icc L H := mem_Icc.2 ⟨by omega, by omega⟩
  have h2 : H ∈ Icc L H := mem_Icc.2 ⟨by omega, le_rfl⟩
  have hsplit : ∀ g : (Bool → Icc L H) → ℝ,
      ∑ s, ((if ∀ k, (s k : ℤ) = H - 2 then 1 / 3 else 0) +
        (if ∀ k, (s k : ℤ) = H then 2 / 3 else 0)) * g s =
      1 / 3 * g (fun _ => ⟨H - 2, h1⟩) + 2 / 3 * g (fun _ => ⟨H, h2⟩) := fun g => by
    simp only [add_mul, sum_add_distrib, sum_ite_mul h1, sum_ite_mul h2]
  refine ⟨⟨⟨fun s => by positivity, ?_⟩, fun j b => ?_⟩, ?_, fun j => ?_⟩
  · have := hsplit (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    norm_num
  · rw [hsplit, hsplit]
    simp only [cost_update]
    unfold cost
    simp only [payoff_self]
    have := extremal_dev (H := H) (a := b) (mem_Icc.1 b.2).2
    push_cast
    linarith
  · rw [hsplit]
    simp only [min_self]
    push_cast
    ring
  · rw [hsplit]
    simp only [payoff_self]
    push_cast
    ring

/-! ### Learners -/

/-- **In $T \ge 1$ rounds of the traveller's dilemma with integer claims in $\{L, \dots, H\}$ and
the reward $2$, regrets at most $\varepsilon T$ against every fixed claim give a mean lower claim at
most $H - 2/3 + 2\varepsilon/3$ when $H \ge L + 1$, for every real $\varepsilon$; when
$H \ge L + 2$, the three rounds $(H - 2, H - 2)$, $(H, H)$, $(H, H)$ have regrets at most $0$ and
mean lower claim $H - 2/3$.** The regret of traveller $j$ against a claim $a$ is its total cost
minus its total cost when it claims $a$ in every round, the other claims unchanged.

1. If $H \ge L + 1$ and every regret is at most $\varepsilon T$, then
   $\frac{1}{T} \sum_t \min(x_0(t), x_1(t)) \le H - 2/3 + 2\varepsilon/3$.
2. If $H \ge L + 2$, the three rounds above have every regret at most $0$ and mean lower claim
   $H - 2/3$.

Source: derived here, from the bound for coarse correlated equilibria applied to the empirical law
of the rounds. -/
theorem average_min_le_and_three_rounds {L H : ℤ} :
    (L + 1 ≤ H → ∀ {T : ℕ} [NeZero T] (play : Fin T → Bool → Icc L H) (ε : ℝ),
      (∀ j a, regret (cost L H 2) play j a ≤ T * ε) →
        (∑ t, ((min (play t false : ℤ) (play t true) : ℤ) : ℝ)) / T ≤ H - 2 / 3 + 2 * ε / 3) ∧
    (∀ hLH : L + 2 ≤ H,
      let p : Fin 3 → Bool → Icc L H := ![fun _ => ⟨H - 2, mem_Icc.2 ⟨by omega, by omega⟩⟩,
        fun _ => ⟨H, mem_Icc.2 ⟨by omega, le_rfl⟩⟩, fun _ => ⟨H, mem_Icc.2 ⟨by omega, le_rfl⟩⟩]
      (∀ j a, regret (cost L H 2) p j a ≤ 0) ∧
        (∑ t, ((min (p t false : ℤ) (p t true) : ℤ) : ℝ)) / 3 = H - 2 / 3) := by
  refine ⟨fun hLH T _ play ε hreg => ?_, fun hLH => ⟨fun j a => ?_, ?_⟩⟩
  · have h := sum_mul_min_le hLH (isCoarseCorrelatedEq_empirical hreg)
    rwa [sum_empirical_mul play (fun s => ((min (s false : ℤ) (s true) : ℤ) : ℝ))] at h
  · unfold regret
    simp only [Fin.sum_univ_three, cost_update]
    unfold cost
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, payoff_self]
    have := extremal_dev (H := H) (a := a) (mem_Icc.1 a.2).2
    push_cast
    linarith
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, min_self]
    push_cast
    ring

/-- **In $T \ge 1$ rounds of the traveller's dilemma with integer claims in $\{L, \dots, H\}$,
$L \le H$, and a real reward $R > 1$, conditional regrets at most $0$ force both travellers to claim
$L$ in every round.** The conditional regret of traveller $j$ for the claims $a$ and $b$ is its
total cost in the rounds where it claimed $a$ minus its total cost in those rounds had it claimed
$b$ instead. If every conditional regret is at most $0$, every round is $(L, L)$.

Source: derived here, from the characterization of correlated equilibria applied to the empirical
law of the rounds, in which a pair that is played has mass at least $1/T$. -/
theorem eq_of_condRegret_nonpos {L H : ℤ} (hLH : L ≤ H) {R : ℝ} (hR : 1 < R) {T : ℕ} [NeZero T]
    (play : Fin T → Bool → Icc L H)
    (hreg : ∀ j (a b : Icc L H), condRegret (cost L H R) play j a b ≤ 0) (t : Fin T) :
    play t = fun _ => ⟨L, left_mem_Icc.2 hLH⟩ := by
  have hce : IsCorrelatedEq (cost L H R) (empirical play) 0 :=
    (isCorrelatedEq_empirical_iff play 0).2 fun j a b => by rw [mul_zero]; exact hreg j a b
  have h := ((isCorrelatedEq_iff_and_isPureNash hLH R).1 hR (empirical play)).1 hce
  -- a profile that is played has empirical mass at least `1 / T`
  have hpos : 0 < empirical play (play t) := by
    unfold empirical
    have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
    have : 0 < #{t' | play t' = play t} :=
      card_pos.2 ⟨t, mem_filter.2 ⟨mem_univ t, rfl⟩⟩
    positivity
  rw [h] at hpos
  by_contra hne
  simp only [hne, ↓reduceIte, lt_irrefl] at hpos

end MathlibExt.GameTheory.TravellersDilemma
