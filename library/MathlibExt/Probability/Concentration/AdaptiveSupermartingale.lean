/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Concentration.AdaptiveEventCount

/-!
# Supermartingales along an adaptive discrete process

Let $\alpha$ be a set, possibly uncountable, and $n \ge 0$. A step kernel assigns to every
$t < n$ and every history $h = (x_0, \dots, x_{t-1}) \in \alpha^t$ a discrete probability law
$K_t(h)$ on $\alpha$; the adaptive process it generates is the law $P_k$ of the histories of
length $k \le n$ obtained by drawing each new coordinate from $K_t$ given the earlier ones, the
law `AdaptiveCount.historyLaw` of `MathlibExt.Probability.Concentration.AdaptiveEventCount`.

* `historyLaw_apply`: $P_k(x_0, \dots, x_{k-1}) = \prod_{t < k} K_t(x_0, \dots, x_{t-1})(x_t)$.
* `map_historyLaw_restrict`: the first $k$ coordinates of a history of law $P_m$ have law $P_k$.
* `IsSupermartingale`, `IsSubmartingale`, `IsMartingale`: a family of real functions
  $X_k : \alpha^k \to \mathbb{R}$ is a supermartingale along the kernel when, at every history
  $h$ of length $k < n$ with $P_k(h) > 0$, the series $\sum_x K_k(h)(x) X_{k+1}(h, x)$ converges
  and is at most $X_k(h)$; a submartingale when it converges and is at least $X_k(h)$; a
  martingale when both hold.
* `isSubmartingale_neg_iff`: $X$ is a submartingale exactly when $-X$ is a supermartingale.

## References

* K. Azuma, *Weighted sums of certain dependent random variables*, Tohoku Mathematical Journal 19
  (1967).
* D. A. Freedman, *On tail probabilities for martingales*, The Annals of Probability 3 (1975).
-/

public section

open scoped ENNReal

namespace ProbabilityTheory.AdaptiveCount

variable {α : Type*} {n : ℕ}

/-! ### The law of the histories -/

/-- **For a step kernel $K$ on $\alpha$ with horizon $n$ and $k \le n$, the adaptive process gives
a history $(x_0, \dots, x_{k-1})$ the probability $\prod_{t < k} K_t(x_0, \dots, x_{t-1})(x_t)$.**
Here $K_t(h)$ is a discrete probability law on $\alpha$ for every $t < n$ and every history $h$ of
length $t$, and the law of the histories of length $k$ draws each new coordinate from $K_t$ given
the earlier ones.

Source: derived here. -/
theorem historyLaw_apply (K : (t : Fin n) → (Fin t → α) → PMF α) (k : ℕ) (hk : k ≤ n)
    (h : Fin k → α) :
    historyLaw K k hk h =
      ∏ t : Fin k, K ⟨t, t.2.trans_le hk⟩ (fun j : Fin t ↦ h (Fin.castLE t.2.le j)) (h t) := by
  induction k with
  | zero =>
    rw [historyLaw, PMF.pure_apply, Subsingleton.elim h Fin.elim0]
    simp
  | succ k ih =>
    have hne : ∀ g : Fin k → α, g ≠ Fin.init h →
        ((K ⟨k, hk⟩ g).map (Fin.snoc g)) h = 0 := fun g hg ↦ by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.2 fun x ↦ ?_
      simp only [ite_eq_right_iff]
      intro hx
      exact absurd (by rw [hx, Fin.init_snoc]) hg
    have heq : ((K ⟨k, hk⟩ (Fin.init h)).map (Fin.snoc (Fin.init h))) h =
        K ⟨k, hk⟩ (Fin.init h) (h (Fin.last k)) := by
      rw [PMF.map_apply, tsum_eq_single (h (Fin.last k))]
      · simp only [Fin.snoc_init_self, ↓reduceIte]
      · intro x hx
        simp only [ite_eq_right_iff]
        intro hx'
        exact absurd (by rw [hx', Fin.snoc_last]) hx
    rw [historyLaw, PMF.bind_apply, tsum_eq_single (Fin.init h)]
    · rw [heq, ih (by omega), Fin.prod_univ_castSucc]
      rfl
    · intro g hg
      rw [hne g hg, mul_zero]

/-- **For a step kernel $K$ on $\alpha$ with horizon $n$ and $k \le m \le n$, the first $k$
coordinates of a history of length $m$ drawn from the adaptive process have the law of the
histories of length $k$.**

Source: derived here. -/
theorem map_historyLaw_restrict (K : (t : Fin n) → (Fin t → α) → PMF α) {k m : ℕ}
    (hkm : k ≤ m) (hm : m ≤ n) :
    (historyLaw K m hm).map (fun h : Fin m → α ↦ fun j : Fin k ↦ h (Fin.castLE hkm j)) =
      historyLaw K k (hkm.trans hm) := by
  induction m, hkm using Nat.le_induction with
  | base =>
    have hid : (fun h : Fin k → α ↦ fun j : Fin k ↦ h (Fin.castLE le_rfl j)) = id := rfl
    rw [hid, PMF.map_id]
  | succ m hkm ih =>
    have hstep : ∀ a : Fin m → α,
        ((K ⟨m, hm⟩ a).map (Fin.snoc a)).map
          (fun h : Fin (m + 1) → α ↦ fun j : Fin k ↦ h (Fin.castLE (by omega) j)) =
        PMF.pure (fun j : Fin k ↦ a (Fin.castLE hkm j)) := fun a ↦ by
      rw [PMF.map_comp]
      have hcomp : ((fun h : Fin (m + 1) → α ↦ fun j : Fin k ↦ h (Fin.castLE (by omega) j)) ∘
          Fin.snoc a) = Function.const α (fun j : Fin k ↦ a (Fin.castLE hkm j)) := by
        funext x j
        simp only [Function.comp_apply, Function.const_apply]
        rw [show (Fin.castLE (by omega : k ≤ m + 1) j : Fin (m + 1)) =
          Fin.castSucc (Fin.castLE hkm j) from Fin.ext rfl, Fin.snoc_castSucc]
      rw [hcomp, PMF.map_const]
    rw [historyLaw, PMF.map_bind, ← ih (by omega)]
    calc _ = (historyLaw K m (by omega)).bind
          (PMF.pure ∘ fun a : Fin m → α ↦ fun j : Fin k ↦ a (Fin.castLE hkm j)) := by
          congr 1
          funext a
          exact hstep a
      _ = _ := PMF.bind_pure_comp _ _

/-! ### Supermartingales -/

/-- **A history-indexed process is a supermartingale along a step kernel when, at every history
$h$ of length $k < n$ of positive probability, the series $\sum_x K_k(h)(x) X_{k+1}(h, x)$
converges and is at most $X_k(h)$.** A history-indexed process is a family of real functions
$X_k$ on the histories of length $k$; only $k \le n$ matter. Here $(h, x)$ is the history $h$
followed by $x$, and the positive probability refers to the adaptive process of the kernel.

Source: in substance, D. A. Freedman, *On tail probabilities for martingales*, The Annals of
Probability 3 (1975). -/
@[expose] def IsSupermartingale (K : (t : Fin n) → (Fin t → α) → PMF α)
    (X : (k : ℕ) → (Fin k → α) → ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
    Summable (fun x ↦ (K ⟨k, hk⟩ h x).toReal * X (k + 1) (Fin.snoc h x)) ∧
      ∑' x, (K ⟨k, hk⟩ h x).toReal * X (k + 1) (Fin.snoc h x) ≤ X k h

/-- **A history-indexed process is a submartingale along a step kernel when, at every history
$h$ of length $k < n$ of positive probability, the series $\sum_x K_k(h)(x) X_{k+1}(h, x)$
converges and is at least $X_k(h)$.** Only the functions $X_k$ with $k \le n$ matter.

Source: in substance, D. A. Freedman, *On tail probabilities for martingales*, The Annals of
Probability 3 (1975). -/
@[expose] def IsSubmartingale (K : (t : Fin n) → (Fin t → α) → PMF α)
    (X : (k : ℕ) → (Fin k → α) → ℝ) : Prop :=
  ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
    Summable (fun x ↦ (K ⟨k, hk⟩ h x).toReal * X (k + 1) (Fin.snoc h x)) ∧
      X k h ≤ ∑' x, (K ⟨k, hk⟩ h x).toReal * X (k + 1) (Fin.snoc h x)

/-- **A history-indexed process is a martingale along a step kernel when it is both a
supermartingale and a submartingale: at every history $h$ of length $k < n$ of positive
probability, the series $\sum_x K_k(h)(x) X_{k+1}(h, x)$ converges to $X_k(h)$.**

Source: in substance, K. Azuma, *Weighted sums of certain dependent random variables*, Tohoku
Mathematical Journal 19 (1967). -/
@[expose] def IsMartingale (K : (t : Fin n) → (Fin t → α) → PMF α)
    (X : (k : ℕ) → (Fin k → α) → ℝ) : Prop :=
  IsSupermartingale K X ∧ IsSubmartingale K X

/-- **A history-indexed process $X$ is a submartingale along a step kernel exactly when $-X$ is a
supermartingale.**

Source: derived here. -/
theorem isSubmartingale_neg_iff (K : (t : Fin n) → (Fin t → α) → PMF α)
    (X : (k : ℕ) → (Fin k → α) → ℝ) :
    IsSubmartingale K X ↔ IsSupermartingale K (fun k h ↦ -X k h) := by
  refine forall_congr' fun k ↦ forall_congr' fun hk ↦ forall_congr' fun h ↦
    imp_congr_right fun _ ↦ ?_
  simp only [mul_neg, summable_neg_iff, tsum_neg, neg_le_neg_iff]

/-- **A history-indexed process is a martingale along a step kernel exactly when, at every history
$h$ of length $k < n$ of positive probability, the series $\sum_x K_k(h)(x) X_{k+1}(h, x)$
converges and equals $X_k(h)$.**

Source: derived here. -/
theorem isMartingale_iff (K : (t : Fin n) → (Fin t → α) → PMF α)
    (X : (k : ℕ) → (Fin k → α) → ℝ) :
    IsMartingale K X ↔ ∀ (k : ℕ) (hk : k < n) (h : Fin k → α), historyLaw K k hk.le h ≠ 0 →
      Summable (fun x ↦ (K ⟨k, hk⟩ h x).toReal * X (k + 1) (Fin.snoc h x)) ∧
        ∑' x, (K ⟨k, hk⟩ h x).toReal * X (k + 1) (Fin.snoc h x) = X k h := by
  constructor
  · rintro ⟨hsup, hsub⟩ k hk h hh
    exact ⟨(hsup k hk h hh).1, le_antisymm (hsup k hk h hh).2 (hsub k hk h hh).2⟩
  · intro hm
    exact ⟨fun k hk h hh ↦ ⟨(hm k hk h hh).1, (hm k hk h hh).2.le⟩,
      fun k hk h hh ↦ ⟨(hm k hk h hh).1, (hm k hk h hh).2.ge⟩⟩

end ProbabilityTheory.AdaptiveCount
