/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
import MathlibExt.Analysis.SpecialFunctions.SoftmaxLimits
import MathlibExt.Probability.FiniteMarkovChainConvergence
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Kullback–Leibler control: the exact deficit

In Kullback–Leibler control, a controller on a finite set of states replaces passive transition
probabilities by its own and pays the relative entropy of the change, while it collects rewards.
With `B x y ≥ 0` the passive transition weight times the exponential of the reward, the objective
of a transition law is the expected sum of `log (B x y / u x y)` along its path.

* `klControl_finiteHorizon`: over a horizon `T` from a state `s₀`, let `w p` be the product of
  `B` along the path `p` and `Z = ∑ₚ w p > 0`. For every law `Q` on paths that charges only paths
  of positive weight, `∑ₚ Q p log (w p / Q p) = log Z - KL(Q ‖ P*)`, with `P* = w / Z`. For a Markov
  law `u` whose path law charges only paths of positive weight, this sum is the expected objective
  of `u`; so `log Z` bounds the objective, the bound is reached exactly when the path law of `u` is
  `P*`, and a Markov law reaches it.
* `klControl_stationary`: if `B v = ρ v` with `v > 0` and `ρ > 0`, then
  `u* x y = B x y v y / (ρ v x)` is a transition matrix, and for every transition matrix `u`
  supported where `B > 0` and every stationary law `π` of `u`, the long-run average objective is
  `∑ₓ π x ∑ᵧ u x y log (B x y / u x y) = log ρ - ∑ₓ π x KL(u x · ‖ u* x ·)`. So `log ρ` bounds it,
  with equality exactly when `u` agrees with `u*` on the states charged by `π`, and `u*` with any
  of its stationary laws reaches it.

For an irreducible `B`, the Perron–Frobenius theorem (`Matrix.IsIrreducible.perron_frobenius`)
gives such `ρ` and `v`, with `ρ` the Perron root.
-/

@[expose] public section

open Finset Real Matrix

namespace Cslib.Algorithms.Lean.MarkovDecision.KLControl

variable {S : Type*} [Fintype S]

-- The product of `g t x_t x_{t+1}` along the path `x_0 = s`, `x_{t+1} = p t`.
private def pathProd {T : ℕ} (g : Fin T → S → S → ℝ) (s : S) (p : Fin T → S) : ℝ :=
  ∏ t, g t (vecCons s p t.castSucc) (p t)

omit [Fintype S] in
private lemma pathProd_cons {T : ℕ} (g : Fin (T + 1) → S → S → ℝ) (s y : S) (q : Fin T → S) :
    pathProd g s (vecCons y q) = g 0 s y * pathProd (fun t ↦ g t.succ) y q := by
  simp only [pathProd]
  rw [Fin.prod_univ_succ, Fin.castSucc_zero, cons_val_zero, cons_val_zero]
  congr 1

-- Sums over paths of length `T + 1` split at the first step.
private lemma sum_cons {T : ℕ} (f : (Fin (T + 1) → S) → ℝ) :
    ∑ p, f p = ∑ y, ∑ q : Fin T → S, f (vecCons y q) := by
  rw [← (Fin.consEquiv fun _ ↦ S).sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype S] in
private lemma pathProd_nonneg {T : ℕ} {g : Fin T → S → S → ℝ} (hg : ∀ t x y, 0 ≤ g t x y)
    (s : S) (p : Fin T → S) : 0 ≤ pathProd g s p :=
  prod_nonneg fun _ _ ↦ hg _ _ _

-- A Markov law gives total mass one to the paths.
private lemma sum_pathProd_eq_one :
    ∀ {T : ℕ} {g : Fin T → S → S → ℝ}, (∀ t x, ∑ y, g t x y = 1) →
      ∀ s, ∑ p, pathProd g s p = 1
  | 0, g, _, s => by simp [pathProd]
  | T + 1, g, hg, s => by
    rw [sum_cons]
    simp only [pathProd_cons, ← mul_sum]
    rw [sum_congr rfl fun y _ ↦ by rw [sum_pathProd_eq_one (fun t x ↦ hg t.succ x) y, mul_one]]
    exact hg 0 s

-- The partition functions `G k x` of the paths with `k` steps from `x`.
private def G (B : S → S → ℝ) : ℕ → S → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => fun x ↦ ∑ y, B x y * G B k y

private lemma G_nonneg {B : S → S → ℝ} (hB : ∀ x y, 0 ≤ B x y) : ∀ k x, 0 ≤ G B k x
  | 0, _ => zero_le_one
  | k + 1, x => sum_nonneg fun y _ ↦ mul_nonneg (hB x y) (G_nonneg hB k y)

private lemma sum_pathProd_B (B : S → S → ℝ) :
    ∀ (T : ℕ) (s : S), ∑ p : Fin T → S, pathProd (fun _ ↦ B) s p = G B T s
  | 0, s => by simp [pathProd, G]
  | T + 1, s => by
    rw [sum_cons]
    simp only [pathProd_cons, ← mul_sum, G]
    exact sum_congr rfl fun y _ ↦ by rw [sum_pathProd_B B T y]

open scoped Classical in
-- The optimal Markov law at time `t` of the horizon `T`; a point mass where `G` vanishes.
private noncomputable def ustar (B : S → S → ℝ) (s₀ : S) (T t : ℕ) (x y : S) : ℝ :=
  if G B (T - t) x = 0 then (if y = s₀ then 1 else 0)
  else B x y * G B (T - (t + 1)) y / G B (T - t) x

private lemma ustar_succ (B : S → S → ℝ) (s₀ : S) (T t : ℕ) :
    ustar B s₀ (T + 1) (t + 1) = ustar B s₀ T t := by
  funext x y
  simp only [ustar, Nat.add_sub_add_right]

-- Along every path, the product of `ustar` times `G` is the product of `B`.
private lemma pathProd_ustar_mul {B : S → S → ℝ} (hB : ∀ x y, 0 ≤ B x y) (s₀ : S) :
    ∀ (T : ℕ) (s : S) (p : Fin T → S),
      pathProd (fun t : Fin T ↦ ustar B s₀ T t) s p * G B T s = pathProd (fun _ ↦ B) s p
  | 0, s, p => by simp [pathProd, G]
  | T + 1, s, p => by
    obtain ⟨y, q, rfl⟩ : ∃ y q, p = vecCons y q := ⟨vecHead p, vecTail p, (cons_head_tail p).symm⟩
    rw [pathProd_cons, pathProd_cons]
    have hsucc : (fun t : Fin T ↦ ustar B s₀ (T + 1) (t.succ : ℕ)) =
        fun t : Fin T ↦ ustar B s₀ T (t : ℕ) := by
      funext t
      rw [Fin.val_succ, ustar_succ]
    simp only [hsucc]
    have ih := pathProd_ustar_mul hB s₀ T y q
    by_cases hG : G B (T + 1) s = 0
    · rw [hG, mul_zero]
      have hterm : B s y * G B T y = 0 :=
        (sum_eq_zero_iff_of_nonneg fun z _ ↦ mul_nonneg (hB s z) (G_nonneg hB T z)).1 hG y
          (mem_univ y)
      rcases mul_eq_zero.1 hterm with h | h
      · rw [h, zero_mul]
      · have hq : pathProd (fun _ ↦ B) y q = 0 := by
          have h0 := sum_pathProd_B B T y
          rw [h] at h0
          exact (sum_eq_zero_iff_of_nonneg fun r _ ↦ pathProd_nonneg (fun _ ↦ hB) y r).1 h0 q
            (mem_univ q)
        rw [hq, mul_zero]
    · have e0 : ustar B s₀ (T + 1) ((0 : Fin (T + 1)) : ℕ) s y =
          B s y * G B T y / G B (T + 1) s := by
        simp [ustar, hG]
      rw [e0, ← ih]
      field_simp

/-- **Kullback–Leibler control over a finite horizon: the exact deficit.** Let $S$ be a finite
set, $B(x, y) \ge 0$ for $x, y \in S$, $T \ge 0$ an integer and $s_0 \in S$. A path is a sequence
$x_0 = s_0, x_1, \dots, x_T$ of states; its weight is $w = \prod_{t < T} B(x_t, x_{t+1})$, and
$Z = \sum w$ over all paths. Suppose $Z > 0$ and let $P^* = w / Z$, a probability on paths. For
probabilities $Q$ and $R$ on paths, with $R > 0$ wherever $Q > 0$, let
$\mathrm{KL}(Q \,\|\, R) = \sum Q \log(Q / R)$ over paths, with $0 \log 0 = 0$.

1. For every probability $Q$ on paths with $w > 0$ wherever $Q > 0$:
   $\sum Q \log(w / Q) = \log Z - \mathrm{KL}(Q \,\|\, P^*)$; hence $\sum Q \log(w / Q) \le \log Z$,
   with equality exactly when $Q = P^*$.
2. Let $u_t(x, \cdot)$, for $t < T$ and $x \in S$, be probability vectors on $S$ (a Markov
   transition law), and let $P_u = \prod_{t < T} u_t(x_t, x_{t+1})$ be its law on paths. Suppose
   $w > 0$ wherever $P_u > 0$, and let $J(u)$ be the expectation under $P_u$ of
   $\sum_{t < T} \log(B(x_t, x_{t+1}) / u_t(x_t, x_{t+1}))$. Then the masses $P_u$ of all paths
   sum to $1$, $J(u) = \log Z - \mathrm{KL}(P_u \,\|\, P^*)$, $J(u) \le \log Z$, and
   $J(u) = \log Z$ exactly when $P_u = P^*$.
3. There is a Markov transition law $u$ with $P_u = P^*$.

Source: items 2 and 3 are derived here; item 1, for laws on a finite set, is M. Gheshlaghi Azar,
M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A General Theoretical
Paradigm to Understand Learning from Human Preferences*, AISTATS 2024, Appendix A.1 (not read;
unverified). Background: E. Todorov, *Efficient computation of optimal actions*, Proceedings of the
National Academy of Sciences 106(28), 11478–11483, 2009 (not read; unverified). -/
theorem klControl_finiteHorizon {B : S → S → ℝ} (hB : ∀ x y, 0 ≤ B x y) (T : ℕ) (s₀ : S) :
    let w : (Fin T → S) → ℝ := fun p ↦ ∏ t, B (vecCons s₀ p t.castSucc) (p t)
    let Z := ∑ p, w p
    0 < Z →
    (∀ Q : (Fin T → S) → ℝ, (∀ p, 0 ≤ Q p) → ∑ p, Q p = 1 → (∀ p, 0 < Q p → 0 < w p) →
      ∑ p, Q p * log (w p / Q p) = log Z - ∑ p, Q p * log (Q p / (w p / Z)) ∧
      ∑ p, Q p * log (w p / Q p) ≤ log Z ∧
      (∑ p, Q p * log (w p / Q p) = log Z ↔ ∀ p, Q p = w p / Z)) ∧
    (∀ u : Fin T → S → S → ℝ, (∀ t x y, 0 ≤ u t x y) → (∀ t x, ∑ y, u t x y = 1) →
      (∀ p, 0 < ∏ t, u t (vecCons s₀ p t.castSucc) (p t) → 0 < w p) →
      let P : (Fin T → S) → ℝ := fun p ↦ ∏ t, u t (vecCons s₀ p t.castSucc) (p t)
      let J := ∑ p, P p *
        ∑ t, log (B (vecCons s₀ p t.castSucc) (p t) / u t (vecCons s₀ p t.castSucc) (p t))
      ∑ p, P p = 1 ∧ J = log Z - ∑ p, P p * log (P p / (w p / Z)) ∧ J ≤ log Z ∧
        (J = log Z ↔ ∀ p, P p = w p / Z)) ∧
    ∃ u : Fin T → S → S → ℝ, (∀ t x y, 0 ≤ u t x y) ∧ (∀ t x, ∑ y, u t x y = 1) ∧
      ∀ p, ∏ t, u t (vecCons s₀ p t.castSucc) (p t) = w p / Z := by
  intro w Z hZ
  have hw0 : ∀ p, 0 ≤ w p := fun p ↦ pathProd_nonneg (fun _ ↦ hB) s₀ p
  -- Item 1: the identity, the bound and its equality case, for every law on paths.
  have item1 : ∀ Q : (Fin T → S) → ℝ, (∀ p, 0 ≤ Q p) → ∑ p, Q p = 1 →
      (∀ p, 0 < Q p → 0 < w p) →
      ∑ p, Q p * log (w p / Q p) = log Z - ∑ p, Q p * log (Q p / (w p / Z)) ∧
      ∑ p, Q p * log (w p / Q p) ≤ log Z ∧
      (∑ p, Q p * log (w p / Q p) = log Z ↔ ∀ p, Q p = w p / Z) := by
    intro Q hQ0 hQ1 hQw
    have hterm : ∀ p, Q p * log (w p / Q p) = Q p * log Z - Q p * log (Q p / (w p / Z)) := by
      intro p
      rcases (hQ0 p).eq_or_lt with h | h
      · rw [← h]
        ring
      · have hwp := hQw p h
        rw [log_div hwp.ne' h.ne', log_div h.ne' (div_pos hwp hZ).ne', log_div hwp.ne' hZ.ne']
        ring
    have hid : ∑ p, Q p * log (w p / Q p) = log Z - ∑ p, Q p * log (Q p / (w p / Z)) := by
      rw [sum_congr rfl fun p _ ↦ hterm p, sum_sub_distrib, ← sum_mul, hQ1, one_mul]
    -- Gibbs' inequality against `P* = w / Z`, with its equality case.
    have hac : ∀ p, w p / Z = 0 → Q p = 0 := by
      intro p hp
      have hwp : w p = 0 := by
        rcases div_eq_zero_iff.1 hp with h | h
        · exact h
        · exact absurd h hZ.ne'
      by_contra hq
      exact absurd hwp (hQw p (lt_of_le_of_ne (hQ0 p) (Ne.symm hq))).ne'
    obtain ⟨hkl, hiff⟩ := Real.sum_mul_log_div_nonneg_eq_zero_iff Q (fun p ↦ w p / Z) hQ0
      (fun p ↦ div_nonneg (hw0 p) hZ.le) hac (by rw [hQ1, ← sum_div, div_self hZ.ne'])
    refine ⟨hid, by linarith, ⟨fun heq ↦ hiff.1 (by linarith), fun heq ↦ ?_⟩⟩
    linarith [hiff.2 heq]
  refine ⟨item1, ?_, ?_⟩
  -- Item 2: the expected objective of a Markov law is the sum of item 1 for its path law.
  · intro u hu0 hu1 hPw P J
    have hP0 : ∀ p, 0 ≤ P p := fun p ↦ pathProd_nonneg hu0 s₀ p
    have hP1 : ∑ p, P p = 1 := sum_pathProd_eq_one hu1 s₀
    have hJ : J = ∑ p, P p * log (w p / P p) := by
      refine sum_congr rfl fun p _ ↦ ?_
      rcases (hP0 p).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · have hwp := hPw p h
        have hu : ∀ t, u t (vecCons s₀ p t.castSucc) (p t) ≠ 0 := fun t ↦
          prod_ne_zero_iff.1 h.ne' t (mem_univ t)
        have hb : ∀ t, B (vecCons s₀ p t.castSucc) (p t) ≠ 0 := fun t ↦
          prod_ne_zero_iff.1 hwp.ne' t (mem_univ t)
        congr 1
        simp only [w, P]
        rw [← prod_div_distrib, log_prod fun t _ ↦ div_ne_zero (hb t) (hu t)]
    obtain ⟨h1, h2, h3⟩ := item1 P hP0 hP1 hPw
    exact ⟨hP1, hJ ▸ h1, hJ ▸ h2, hJ ▸ h3⟩
  -- Item 3: the optimal Markov law.
  · refine ⟨fun t ↦ ustar B s₀ T t, fun t x y ↦ ?_, fun t x ↦ ?_, fun p ↦ ?_⟩
    · simp only [ustar]
      split_ifs
      · exact zero_le_one
      · exact le_refl 0
      · exact div_nonneg (mul_nonneg (hB x y) (G_nonneg hB _ y)) (G_nonneg hB _ x)
    · simp only [ustar]
      split_ifs with hG
      · rw [Finset.sum_eq_single s₀ (fun b _ hb ↦ by simp [hb]) fun h ↦ absurd (mem_univ _) h]
        simp
      · have hk : T - (t : ℕ) = T - ((t : ℕ) + 1) + 1 := by omega
        rw [← sum_div, div_eq_one_iff_eq hG, hk]
        rfl
    · have hZG : Z = G B T s₀ := sum_pathProd_B B T s₀
      have h := pathProd_ustar_mul hB s₀ T s₀ p
      rw [← hZG] at h
      rw [eq_div_iff hZ.ne']
      exact h

/-- **Kullback–Leibler control in the long run: the exact deficit.** Let $S$ be a nonempty
finite set, $B(x, y) \ge 0$ for $x, y \in S$, and let $v(x) > 0$ and $\rho > 0$ satisfy
$\sum_y B(x, y) v(y) = \rho\, v(x)$ for every $x$. Let $u^*(x, y) = B(x, y) v(y) / (\rho\, v(x))$.
For probability vectors $a$ and $b$ on $S$, with $b > 0$ wherever $a > 0$, let
$\mathrm{KL}(a \,\|\, b) = \sum_y a(y) \log(a(y) / b(y))$, with $0 \log 0 = 0$.

1. Every row $u^*(x, \cdot)$ is a probability vector, and $u^*(x, y) > 0$ exactly when
   $B(x, y) > 0$.
2. Let $u$ be a transition matrix on $S$ (rows that are probability vectors) with $B(x, y) > 0$
   wherever $u(x, y) > 0$, and let $\pi$ be a probability vector on $S$ with
   $\sum_x \pi(x) u(x, y) = \pi(y)$ for every $y$. Let
   $J = \sum_x \pi(x) \sum_y u(x, y) \log(B(x, y) / u(x, y))$. Then
   $J = \log\rho - \sum_x \pi(x)\, \mathrm{KL}(u(x, \cdot) \,\|\, u^*(x, \cdot))$, $J \le \log\rho$,
   and $J = \log\rho$ exactly when $u(x, \cdot) = u^*(x, \cdot)$ for every $x$ with $\pi(x) > 0$.
3. The matrix $u^*$ has a stationary probability vector $\pi$, and for it
   $\sum_x \pi(x) \sum_y u^*(x, y) \log(B(x, y) / u^*(x, y)) = \log\rho$.

Source: derived here. Background: E. Todorov, *Efficient computation of optimal actions*,
Proceedings of the National Academy of Sciences 106(28), 11478–11483, 2009 (not read;
unverified). -/
theorem klControl_stationary [Nonempty S] {B : Matrix S S ℝ} {ρ : ℝ} {v : S → ℝ}
    (hB : ∀ x y, 0 ≤ B x y) (hv : ∀ x, 0 < v x) (hρ : 0 < ρ) (hBv : B *ᵥ v = ρ • v) :
    let ustar : Matrix S S ℝ := Matrix.of fun x y ↦ B x y * v y / (ρ * v x)
    (∀ x, ∑ y, ustar x y = 1) ∧ (∀ x y, 0 < ustar x y ↔ 0 < B x y) ∧
    (∀ (u : Matrix S S ℝ) (ν : S → ℝ), (∀ x y, 0 ≤ u x y) → (∀ x, ∑ y, u x y = 1) →
      (∀ x y, 0 < u x y → 0 < B x y) → (∀ x, 0 ≤ ν x) → ∑ x, ν x = 1 → ν ᵥ* u = ν →
      ∑ x, ν x * ∑ y, u x y * log (B x y / u x y) =
          log ρ - ∑ x, ν x * ∑ y, u x y * log (u x y / ustar x y) ∧
        ∑ x, ν x * ∑ y, u x y * log (B x y / u x y) ≤ log ρ ∧
        (∑ x, ν x * ∑ y, u x y * log (B x y / u x y) = log ρ ↔
          ∀ x, 0 < ν x → ∀ y, u x y = ustar x y)) ∧
    ∃ ν : S → ℝ, (∀ x, 0 ≤ ν x) ∧ ∑ x, ν x = 1 ∧ ν ᵥ* ustar = ν ∧
      ∑ x, ν x * ∑ y, ustar x y * log (B x y / ustar x y) = log ρ := by
  intro ustar
  classical
  have hBv' : ∀ x, ∑ y, B x y * v y = ρ * v x := fun x ↦ by
    simpa [mulVec, dotProduct] using congrFun hBv x
  have hus0 : ∀ x y, 0 ≤ ustar x y := fun x y ↦
    div_nonneg (mul_nonneg (hB x y) (hv y).le) (mul_pos hρ (hv x)).le
  have hus1 : ∀ x, ∑ y, ustar x y = 1 := fun x ↦ by
    simp only [ustar, of_apply]
    rw [← sum_div, hBv', div_self (mul_pos hρ (hv x)).ne']
  have huspos : ∀ x y, 0 < ustar x y ↔ 0 < B x y := fun x y ↦ by
    simp only [ustar, of_apply]
    rw [div_pos_iff_of_pos_right (mul_pos hρ (hv x)), mul_pos_iff_of_pos_right (hv y)]
  -- The identity, the bound and its equality case.
  have main : ∀ (u : Matrix S S ℝ) (ν : S → ℝ), (∀ x y, 0 ≤ u x y) → (∀ x, ∑ y, u x y = 1) →
      (∀ x y, 0 < u x y → 0 < B x y) → (∀ x, 0 ≤ ν x) → ∑ x, ν x = 1 → ν ᵥ* u = ν →
      ∑ x, ν x * ∑ y, u x y * log (B x y / u x y) =
          log ρ - ∑ x, ν x * ∑ y, u x y * log (u x y / ustar x y) ∧
        ∑ x, ν x * ∑ y, u x y * log (B x y / u x y) ≤ log ρ ∧
        (∑ x, ν x * ∑ y, u x y * log (B x y / u x y) = log ρ ↔
          ∀ x, 0 < ν x → ∀ y, u x y = ustar x y) := by
    intro u ν hu0 hu1 hsupp hν0 hν1 hν
    have hterm : ∀ x y, u x y * log (B x y / u x y) =
        u x y * (log ρ + log (v x) - log (v y)) - u x y * log (u x y / ustar x y) := by
      intro x y
      rcases (hu0 x y).eq_or_lt with h | h
      · rw [← h]
        ring
      · have hb := hsupp x y h
        have hs := (huspos x y).2 hb
        simp only [ustar, of_apply] at hs ⊢
        rw [log_div hb.ne' h.ne', log_div h.ne' hs.ne',
          log_div (mul_pos hb (hv y)).ne' (mul_pos hρ (hv x)).ne', log_mul hb.ne' (hv y).ne',
          log_mul hρ.ne' (hv x).ne']
        ring
    have hstat : ∀ y, ∑ x, ν x * u x y = ν y := fun y ↦ by
      simpa [vecMul, dotProduct] using congrFun hν y
    have hrow : ∀ x, ν x * ∑ y, u x y * log (B x y / u x y) =
        ν x * (log ρ + log (v x)) - ∑ y, ν x * u x y * log (v y) -
          ν x * ∑ y, u x y * log (u x y / ustar x y) := by
      intro x
      rw [sum_congr rfl fun y _ ↦ hterm x y, sum_sub_distrib]
      have e : ∑ y, u x y * (log ρ + log (v x) - log (v y)) =
          (log ρ + log (v x)) - ∑ y, u x y * log (v y) := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hu1 x, one_mul]
      rw [e, mul_sub, mul_sub, mul_sum]
      simp only [mul_assoc]
    have hcross : ∑ x, ∑ y, ν x * u x y * log (v y) = ∑ y, ν y * log (v y) := by
      rw [sum_comm]
      exact sum_congr rfl fun y _ ↦ by rw [← sum_mul, hstat y]
    have hid : ∑ x, ν x * ∑ y, u x y * log (B x y / u x y) =
        log ρ - ∑ x, ν x * ∑ y, u x y * log (u x y / ustar x y) := by
      rw [sum_congr rfl fun x _ ↦ hrow x, sum_sub_distrib, sum_sub_distrib, hcross]
      simp only [mul_add, sum_add_distrib, ← sum_mul, hν1, one_mul]
      ring
    -- Each relative entropy is nonnegative, and vanishes exactly when the rows agree.
    have hgibbs : ∀ x, 0 ≤ ∑ y, u x y * log (u x y / ustar x y) ∧
        (∑ y, u x y * log (u x y / ustar x y) = 0 ↔ ∀ y, u x y = ustar x y) := fun x ↦
      Real.sum_mul_log_div_nonneg_eq_zero_iff (u x) (ustar x) (hu0 x) (hus0 x)
        (fun y hy ↦ by
          by_contra h
          exact absurd hy ((huspos x y).2 (hsupp x y (lt_of_le_of_ne (hu0 x y) (Ne.symm h)))).ne')
        (by rw [hu1 x, hus1 x])
    have hkl : ∀ x, 0 ≤ ∑ y, u x y * log (u x y / ustar x y) := fun x ↦ (hgibbs x).1
    have hsum : 0 ≤ ∑ x, ν x * ∑ y, u x y * log (u x y / ustar x y) :=
      sum_nonneg fun x _ ↦ mul_nonneg (hν0 x) (hkl x)
    refine ⟨hid, by linarith, ⟨fun heq x hx y ↦ ?_, fun heq ↦ ?_⟩⟩
    · have h0 : ∑ x, ν x * ∑ y, u x y * log (u x y / ustar x y) = 0 := by linarith
      have hx0 := (sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_nonneg (hν0 x) (hkl x)).1 h0 x
        (mem_univ x)
      exact (hgibbs x).2.1 ((mul_eq_zero.1 hx0).resolve_left hx.ne') y
    · have h0 : ∑ x, ν x * ∑ y, u x y * log (u x y / ustar x y) = 0 := by
        refine sum_eq_zero fun x _ ↦ ?_
        rcases (hν0 x).eq_or_lt with h | h
        · rw [← h, zero_mul]
        · rw [(hgibbs x).2.2 (heq x h), mul_zero]
      linarith
  refine ⟨hus1, huspos, main, ?_⟩
  -- The optimal transition matrix and a stationary law of it reach `log ρ`.
  have hrow : ustar ∈ rowStochastic ℝ S := mem_rowStochastic_iff_sum.2 ⟨hus0, hus1⟩
  obtain ⟨ν, hν0, hν1, hν⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hrow
  refine ⟨ν, hν0, hν1, hν, ?_⟩
  have h := (main ustar ν hus0 hus1 (fun x y h ↦ (huspos x y).1 h) hν0 hν1 hν).2.2.2
  exact h fun _ _ _ ↦ rfl

end Cslib.Algorithms.Lean.MarkovDecision.KLControl
