/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Safety of a sampled simplex architecture with latency

A plant evolves in continuous time under a primary or a backup controller. At sampled decision
times a monitor bounds, from a state estimate, the states that the primary controller can reach
over a lookahead horizon. It keeps the primary controller only if this bound lies in a set `R`,
contained in the safe set, that the backup controller keeps robustly invariant; otherwise it
switches to the backup controller, which takes effect within a nonnegative latency bound and
stays in effect. Suppose the lookahead horizon covers a decision period plus the latency bound,
and the primary controller is kept at the first decision time, or the backup controller is
already in effect there with the state in `R`. Then the state stays in the safe set from the
first decision time on.

The closed loops are represented by their trajectories: `primary a b y` and `backup a b y` say
that on the time interval `[a, b]`, `y` is a trajectory of the plant under the respective
controller and some admissible disturbance. The set `B` of times at which the backup controller
is in effect records the switching.

## References

* [K. L. Hobbs, M. L. Mote, M. C. L. Abate, S. D. Coogan and E. M. Feron, *Run time assurance for
  safety-critical systems: an introduction to safety filtering approaches for complex control
  systems*, arXiv:2110.03506v2 (the section introducing the simplex architecture, pp. 27–28;
  latched implementations, pp. 20–21; the implicit simplex filter, pp. 34–35)][hobbs2022runtime]
-/

public section

open Filter Set

namespace ControlTheory

/-- **Safety of a sampled simplex architecture with latency.** Let $X$ be a set of states with a
function $d : X \times X \to \mathbb{R}$, the distance, of which no property is assumed (on
$\mathbb{R}^n$ with a norm, $d(u, v) = \|u - v\|$), and let $x : \mathbb{R} \to X$ be the state of
a plant that evolves in continuous time under a primary or a backup controller. For reals $a, b$
and a path $y : \mathbb{R} \to X$, two given predicates $\mathrm{Prim}(a, b, y)$ and
$\mathrm{Back}(a, b, y)$ say that on the time interval $[a, b]$, $y$ is a trajectory of the plant
under the primary, respectively the backup, controller and some admissible disturbance; no
property of these two predicates is assumed. The backup controller is in effect at the times in a
set $B \subseteq \mathbb{R}$ and the primary controller at the other times. From the first decision
time $t_0$ on, $x$ follows the controller in effect: for $t_0 \le a \le b$, $\mathrm{Prim}(a, b, x)$
holds if no time in the open interval $(a, b)$ is in $B$, and $\mathrm{Back}(a, b, x)$ holds if
every time in $(a, b)$ is in $B$ (so both hold when $a = b$). At the decision time $t_k$ the
monitor has an estimate $\hat x_k \in X$ and a set $Q_k \subseteq X$, and it either keeps the
primary controller (the decision $K_k$ holds) or decides a switch to the backup controller ($K_k$
fails). Let $R \subseteq \mathrm{Safe} \subseteq X$, let $\varepsilon$, $\delta$, $h_{\max}$ and
$\ell_{\max}$ be reals, and assume:

1. robust backup invariance: for every time $a$ and every path $y$ with $y(a) \in R$ and
   $\mathrm{Back}(a, b, y)$ for every $b \ge a$, $y(s) \in R$ for every $s \ge a$;
2. sound lookahead: $d(x(t_k), \hat x_k) \le \varepsilon$ for every $k$, and $y(t_k + \tau) \in Q_k$
   for every path $y$ and every $\tau$ with $0 \le \tau \le \delta$,
   $\mathrm{Prim}(t_k, t_k + \tau, y)$ and $d(y(t_k), \hat x_k) \le \varepsilon$;
3. timing: $t_0 < t_1 < \cdots$ with $t_k \to \infty$ as $k \to \infty$,
   $t_{k+1} - t_k \le h_{\max}$ for every $k$, the latency bound satisfies $\ell_{\max} \ge 0$, a
   switch decided at $t_k$ takes effect within $\ell_{\max}$ (some time in
   $[t_k, t_k + \ell_{\max}]$ is in $B$), and $h_{\max} + \ell_{\max} \le \delta$;
4. decision rule: $K_k$ implies $Q_k \subseteq R$, and switching is latched: if $a \in B$ and
   $a \ge t_0$, then every time $s \ge a$ is in $B$.

Nothing else relates the decisions $K_k$ and the set $B$; in particular the backup controller may
take effect without a decided switch. If $K_0$ holds, or $t_0 \in B$ and $x(t_0) \in R$, then
$x(s) \in \mathrm{Safe}$ for every $s \ge t_0$.

Source: [K. L. Hobbs, M. L. Mote, M. C. L. Abate, S. D. Coogan and E. M. Feron, *Run time
assurance for safety-critical systems: an introduction to safety filtering approaches for complex
control systems*, arXiv:2110.03506v2 (the section introducing the simplex architecture, with its
plant, primary controller, backup controller, boundary monitor and decision logic, pp. 27–28;
latched implementations, pp. 20–21; the implicit simplex filter, which uses an overapproximation
of the reachable set and a robustly forward invariant backup set in the nondeterministic case,
pp. 34–35)][hobbs2022runtime]. The continuous-time composition with sampling and latency is
derived here. -/
theorem sampled_simplex_safety {X : Type*} [Dist X]
    (primary backup : ℝ → ℝ → (ℝ → X) → Prop) (x : ℝ → X) (B : Set ℝ) (t : ℕ → ℝ)
    (hprimary : ∀ a b, t 0 ≤ a → a ≤ b → Ioo a b ⊆ Bᶜ → primary a b x)
    (hbackup : ∀ a b, t 0 ≤ a → a ≤ b → Ioo a b ⊆ B → backup a b x)
    (Safe R : Set X) (hRS : R ⊆ Safe)
    (hinv : ∀ a (y : ℝ → X), (∀ b ≥ a, backup a b y) → y a ∈ R → ∀ s ≥ a, y s ∈ R)
    (xhat : ℕ → X) (Q : ℕ → Set X) (ε δ : ℝ) (hest : ∀ k, dist (x (t k)) (xhat k) ≤ ε)
    (hsound : ∀ k, ∀ τ ∈ Icc 0 δ, ∀ y : ℝ → X, primary (t k) (t k + τ) y →
      dist (y (t k)) (xhat k) ≤ ε → y (t k + τ) ∈ Q k)
    (ht : StrictMono t) (ht_top : Tendsto t atTop atTop) (hmax ℓmax : ℝ)
    (hgap : ∀ k, t (k + 1) - t k ≤ hmax) (keep : ℕ → Prop)
    (hlat : ∀ k, ¬ keep k → ∃ σ ∈ Icc (t k) (t k + ℓmax), σ ∈ B)
    (hℓ : 0 ≤ ℓmax) (hδ : hmax + ℓmax ≤ δ) (hkeep : ∀ k, keep k → Q k ⊆ R)
    (hlatch : ∀ a ∈ B, t 0 ≤ a → Ici a ⊆ B) (hinit : keep 0 ∨ (t 0 ∈ B ∧ x (t 0) ∈ R)) :
    ∀ s ≥ t 0, x s ∈ Safe := by
  classical
  -- Up to the first time the backup controller is in effect, the state is in `R`.
  have hpre : ∀ s, t 0 ≤ s → Ioo (t 0) s ⊆ Bᶜ → x s ∈ R := by
    intro s hs hB
    have hprim : ∀ j, t j ≤ s → primary (t j) s x := fun j hj ↦
      hprimary _ _ (ht.monotone (Nat.zero_le j)) hj
        ((Ioo_subset_Ioo_left (ht.monotone (Nat.zero_le j))).trans hB)
    -- A decision at `t j` that keeps the primary controller covers `s` if `s ≤ t j + δ`.
    have hQ : ∀ j, keep j → t j ≤ s → s - t j ≤ δ → x s ∈ R := by
      intro j hj hjs hsδ
      have e : t j + (s - t j) = s := by ring
      have h := hsound j (s - t j) ⟨sub_nonneg.mpr hjs, hsδ⟩ x (by rw [e]; exact hprim j hjs)
        (hest j)
      rw [e] at h
      exact hkeep j hj h
    -- `t K` is the last decision time at or before `s`.
    have hex : ∃ k, s < t (k + 1) := by
      obtain ⟨k, hk⟩ := (ht_top.eventually_gt_atTop s).exists
      exact ⟨k, hk.trans (ht (Nat.lt_succ_self k))⟩
    obtain ⟨K, hK, hKmin⟩ : ∃ K, s < t (K + 1) ∧ ∀ j < K, ¬ s < t (j + 1) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩
    have htK : t K ≤ s := by
      cases K with
      | zero => exact hs
      | succ j => exact not_lt.mp (hKmin j (Nat.lt_succ_self j))
    by_cases hall : ∀ j ≤ K, keep j
    · exact hQ K (hall K le_rfl) htK (by linarith [hgap K])
    · have hsw : ∃ j, j ≤ K ∧ ¬ keep j := by
        by_contra h
        exact hall fun j hj ↦ by
          by_contra hk
          exact h ⟨j, hj, hk⟩
      -- `t m` is the first decision time at which a switch is decided.
      obtain ⟨m, ⟨hmK, hm⟩, hmin⟩ : ∃ m, (m ≤ K ∧ ¬ keep m) ∧ ∀ j < m, ¬ (j ≤ K ∧ ¬ keep j) :=
        ⟨Nat.find hsw, Nat.find_spec hsw, fun j hj ↦ Nat.find_min hsw hj⟩
      obtain ⟨σ, ⟨hσ₁, hσ₂⟩, hσB⟩ := hlat m hm
      cases m with
      | zero =>
        obtain ⟨h0B, h0R⟩ := hinit.resolve_left hm
        rcases hs.eq_or_lt with h | h
        · rw [← h]
          exact h0R
        · exact absurd (hlatch _ h0B le_rfl (mem_Ici.mpr (by linarith)))
            (hB ⟨by linarith, by linarith⟩ : (t 0 + s) / 2 ∉ B)
      | succ j =>
        have hj : keep j := by
          by_contra hj
          exact hmin j (Nat.lt_succ_self j) ⟨by omega, hj⟩
        -- The switch decided at `t (j + 1)` takes effect at `σ ≥ s`.
        have hsσ : s ≤ σ := by
          by_contra hσs
          exact hB ⟨(ht (Nat.succ_pos j)).trans_le hσ₁, not_le.mp hσs⟩ hσB
        have hjK : t (j + 1) ≤ t K := ht.monotone hmK
        exact hQ j hj (by linarith [ht (Nat.lt_succ_self j)]) (by linarith [hgap j])
  intro s hs
  apply hRS
  by_cases hB : Ioo (t 0) s ⊆ Bᶜ
  · exact hpre s hs hB
  · -- Otherwise the backup controller is in effect from `a`, the infimum of its times.
    obtain ⟨b, hb, hbB⟩ := not_subset.mp hB
    have hbB' : b ∈ B := Classical.byContradiction fun h ↦ hbB h
    set S : Set ℝ := {u | u ∈ B ∧ t 0 ≤ u}
    have hSne : S.Nonempty := ⟨b, hbB', hb.1.le⟩
    have hSbdd : BddBelow S := ⟨t 0, fun u hu ↦ hu.2⟩
    have ha₀ : t 0 ≤ sInf S := le_csInf hSne fun u hu ↦ hu.2
    have has : sInf S ≤ s := (csInf_le hSbdd ⟨hbB', hb.1.le⟩).trans hb.2.le
    have hpre_a : Ioo (t 0) (sInf S) ⊆ Bᶜ := fun u hu huB ↦
      not_lt.mpr (csInf_le hSbdd ⟨huB, hu.1.le⟩) hu.2
    have hback : ∀ b' ≥ sInf S, backup (sInf S) b' x := fun b' hb' ↦
      hbackup _ _ ha₀ hb' fun u hu ↦ by
        obtain ⟨v, hv, hvu⟩ := exists_lt_of_csInf_lt hSne hu.1
        exact hlatch v hv.1 hv.2 (mem_Ici.mpr hvu.le)
    exact hinv _ x hback (hpre _ ha₀ hpre_a) s has

end ControlTheory
