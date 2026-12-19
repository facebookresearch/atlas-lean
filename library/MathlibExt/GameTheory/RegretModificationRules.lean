/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Regret
import Mathlib.Algebra.Order.Group.OrderIso

/-!
# Regret against a family of modification rules

Let `K` be a finite type of actions, `T` a number of rounds, `play t : K → ℝ` the weights played
in round `t` (usually probability distributions) and `loss t : K → ℝ` the losses. A memoryless
modification rule is a map `f : K → K`; it moves the weight that a round puts on each action `i`
to `f i`. For a family of rules `F j`, indexed by a nonempty finite type `ι`, the regret against
the family (`modificationRegret`) is

`max_j ∑ t, ∑ i, play t i * (loss t i - loss t (F j i))`.

Internal regret (`internalRegret`) is the regret against the rules `Function.update id a b`, which
send `a` to `b` and fix every other action, indexed by all pairs `(a, b)` of actions.

## Main definitions

* `modificationRegret`: the regret against a family of modification rules.
* `internalRegret`: internal regret.

## Main results

* `modificationRegret_const_eq_externalRegret`: against the constant maps, the regret is the
  external regret `externalRegret` when the weights of each round sum to `1`.
* `modificationRegret_id_eq_swapRegret`: against all maps, the regret is the swap regret
  `swapRegret`.
* `internalRegret_eq_sup'`: internal regret is `max_{a, b} ∑ t, play t a * (loss t a - loss t b)`.
* `internalRegret_nonneg`: internal regret is nonnegative, as the rule sending `a` to `a` is the
  identity.

## References

* A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", in N. Nisan,
  T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*, Cambridge
  University Press, 2007, Chapter 4, Section 4.2.
* A. Blum and Y. Mansour, "From External to Internal Regret", *Journal of Machine Learning
  Research* 8 (2007), 1307–1324, Section 2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Regret

variable {K : Type*} [Fintype K] {T : ℕ}

/-- **Regret against modification rules.** Let $K$ be a finite type of actions, $T$ a number of
rounds, $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds $t < T$ and actions
$i \in K$, and $(F_j)_{j \in \iota}$ a family of maps $F_j : K \to K$ (memoryless modification
rules), indexed by a nonempty finite type $\iota$. The regret against the family is

$$\max_{j \in \iota} \sum_{t < T} \sum_{i \in K} p_t(i) \bigl(\ell_t(i) - \ell_t(F_j(i))\bigr).$$

The type $K$ may be empty and $T$ may be $0$; then every sum is $0$, and so is the regret.

Source: A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", Chapter 4 of
N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
Cambridge University Press, 2007, Section 4.2, pp. 7–8 of the authors' copy (paraphrased: it
defines this regret for a finite set of memoryless modification rules, probability distributions
$p_t$ and losses in $[0, 1]$). -/
def modificationRegret {ι : Type*} [Fintype ι] [Nonempty ι] (F : ι → K → K)
    (play loss : Fin T → K → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j =>
    ∑ t, ∑ i, play t i * (loss t i - loss t (F j i))

-- The total gain of each rule of a family is at most the regret against the family.
theorem le_modificationRegret {ι : Type*} [Fintype ι] [Nonempty ι] (F : ι → K → K)
    (play loss : Fin T → K → ℝ) (j : ι) :
    ∑ t, ∑ i, play t i * (loss t i - loss t (F j i)) ≤ modificationRegret F play loss :=
  Finset.le_sup' (fun j => ∑ t, ∑ i, play t i * (loss t i - loss t (F j i)))
    (Finset.mem_univ j)

-- The regret against a family that contains the identity map is nonnegative.
theorem modificationRegret_nonneg_of_eq_id {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : ι → K → K) {j : ι} (hj : F j = id) (play loss : Fin T → K → ℝ) :
    0 ≤ modificationRegret F play loss := by
  refine le_of_eq_of_le ?_ (le_modificationRegret F play loss j)
  simp [hj]

-- `c - min_j g j = max_j (c - g j)`, by the order-reversing equivalence `x ↦ c - x`.
private theorem sub_inf'_eq_sup'_sub {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ)
    (g : ι → ℝ) :
    c - Finset.univ.inf' Finset.univ_nonempty g =
      Finset.univ.sup' Finset.univ_nonempty fun j => c - g j := by
  have h := congrArg OrderDual.ofDual
    (map_finset_inf' (OrderIso.subLeft c) Finset.univ_nonempty g)
  rw [OrderIso.subLeft_apply, OrderDual.ofDual_toDual, Finset.ofDual_inf'] at h
  exact h

/-- **Regret against the constant maps is external regret.** Let $K$ be a nonempty finite type of
actions, $T$ a number of rounds, and $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds
$t < T$ and actions $i \in K$, such that $\sum_{i \in K} p_t(i) = 1$ for every round $t$, as for
probability distributions. Then the regret against the family of constant maps
$(i \mapsto b)_{b \in K}$ (`modificationRegret`) is the external regret (`externalRegret`)

$$\sum_{t < T} \sum_{i \in K} p_t(i)\,\ell_t(i) - \min_{b \in K} \sum_{t < T} \ell_t(b).$$

Source: A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", Chapter 4 of
*Algorithmic Game Theory*, Cambridge University Press, 2007, Section 4.2, which notes, for
probability distributions $p_t$, that the external regret setting is equivalent to the rules
$F_i$, $i \in K$, where $F_i$ always outputs the action $i$. -/
theorem modificationRegret_const_eq_externalRegret [Nonempty K] (play loss : Fin T → K → ℝ)
    (hplay : ∀ t, ∑ i, play t i = 1) :
    modificationRegret (Function.const K) play loss = externalRegret play loss := by
  rw [modificationRegret, externalRegret, sub_inf'_eq_sup'_sub]
  refine Finset.sup'_congr _ rfl fun b _ => ?_
  simp only [Function.const_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hplay,
    one_mul, expectedLoss, cumulativeLoss]

/-- **Regret against all maps is swap regret.** Let $K$ be a nonempty finite type of actions, $T$
a number of rounds, and $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds $t < T$ and
actions $i \in K$. Then the regret against the family of all maps $\delta : K \to K$, each indexed
by itself (`modificationRegret`), is the swap regret (`swapRegret`)

$$\sum_{t < T} \sum_{i \in K} p_t(i)\,\ell_t(i)
  - \min_{\delta : K \to K} \sum_{t < T} \sum_{i \in K} p_t(i)\,\ell_t(\delta(i)).$$

Source: A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", Chapter 4 of
*Algorithmic Game Theory*, Cambridge University Press, 2007, Section 4.2, which defines swap
regret as the regret against all maps of the actions to themselves, for probability
distributions $p_t$ and losses in $[0, 1]$. -/
theorem modificationRegret_id_eq_swapRegret [DecidableEq K] [Nonempty K]
    (play loss : Fin T → K → ℝ) :
    modificationRegret (id : (K → K) → K → K) play loss = swapRegret play loss := by
  rw [modificationRegret, swapRegret, sub_inf'_eq_sup'_sub]
  refine Finset.sup'_congr _ rfl fun δ _ => ?_
  simp only [id, mul_sub, Finset.sum_sub_distrib, expectedLoss]

-- In one round, the gain of the rule `Function.update id a b`, which sends `a` to `b` and fixes
-- every other action, is `p a * (ℓ a - ℓ b)`.
theorem sum_mul_sub_update [DecidableEq K] (p ℓ : K → ℝ) (a b : K) :
    ∑ i, p i * (ℓ i - ℓ (Function.update id a b i)) = p a * (ℓ a - ℓ b) := by
  rw [Finset.sum_eq_single a (fun i _ hi => by rw [Function.update_of_ne hi, id, sub_self,
    mul_zero]) (fun h => absurd (Finset.mem_univ a) h), Function.update_self]

/-- **Internal regret.** Let $K$ be a nonempty finite type of actions, $T$ a number of rounds,
and $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds $t < T$ and actions $i \in K$.
For actions $a$ and $b$, let $f_{a \to b}$ (`Function.update id a b`) be the modification rule
that sends $a$ to $b$ and fixes every other action. The internal regret is the regret against the
family $(f_{a \to b})_{(a, b) \in K \times K}$ (`modificationRegret`), indexed by all pairs of
actions, those with $a = b$ included:

$$\max_{(a, b) \in K \times K} \sum_{t < T} \sum_{i \in K}
  p_t(i) \bigl(\ell_t(i) - \ell_t(f_{a \to b}(i))\bigr).$$

Source: A. Blum and Y. Mansour, "From External to Internal Regret", *Journal of Machine Learning
Research* 8 (2007), Section 2, for probability distributions $p_t$ and losses in $[0, 1]$, as the
regret against the rules $F_{i,j}$, $i \ne j$, with $F_{i,j}(i) = j$ and $F_{i,j}(i') = i'$ for
$i' \ne i$, together with the identity. Chapter 4 of *Algorithmic Game Theory* (Cambridge
University Press, 2007), Section 4.2, takes the rules $F_{i,j}$ without the identity. -/
def internalRegret [DecidableEq K] [Nonempty K] (play loss : Fin T → K → ℝ) : ℝ :=
  modificationRegret (fun ab : K × K => Function.update id ab.1 ab.2) play loss

/-- **Internal regret as the best single switch.** Let $K$ be a nonempty finite type of actions,
$T$ a number of rounds, and $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds $t < T$
and actions $i \in K$. Then the internal regret (`internalRegret`) is

$$\max_{(a, b) \in K \times K} \sum_{t < T} p_t(a) \bigl(\ell_t(a) - \ell_t(b)\bigr).$$

Source: A. Blum and Y. Mansour, "From External to Internal Regret", *Journal of Machine Learning
Research* 8 (2007), Section 2, and "Learning, Regret Minimization, and Equilibria", Chapter 4 of
*Algorithmic Game Theory*, Cambridge University Press, 2007, Section 4.2, both for probability
distributions $p_t$ and losses in $[0, 1]$. -/
theorem internalRegret_eq_sup' [DecidableEq K] [Nonempty K] (play loss : Fin T → K → ℝ) :
    internalRegret play loss =
      Finset.univ.sup' Finset.univ_nonempty fun ab : K × K =>
        ∑ t, play t ab.1 * (loss t ab.1 - loss t ab.2) := by
  rw [internalRegret, modificationRegret]
  exact Finset.sup'_congr _ rfl fun ab _ =>
    Finset.sum_congr rfl fun t _ => sum_mul_sub_update (play t) (loss t) ab.1 ab.2

/-- **Internal regret is nonnegative.** Let $K$ be a nonempty finite type of actions, $T$ a number
of rounds, and $p_t(i)$ real weights and $\ell_t(i)$ real losses, for rounds $t < T$ and actions
$i \in K$. Then the internal regret (`internalRegret`) is nonnegative: for an action $a$, the
rule $f_{a \to a}$, which sends $a$ to $a$ and fixes every other action, is the identity, whose
total gain is $0$.

Source: the internal regret is that of A. Blum and Y. Mansour, "From External to Internal
Regret", *Journal of Machine Learning Research* 8 (2007), Section 2, whose rules include the
identity. The section does not state the bound. -/
theorem internalRegret_nonneg [DecidableEq K] [Nonempty K] (play loss : Fin T → K → ℝ) :
    0 ≤ internalRegret play loss := by
  obtain ⟨a⟩ := ‹Nonempty K›
  exact modificationRegret_nonneg_of_eq_id _ (j := (a, a)) (Function.update_eq_self a id)
    play loss

end MathlibExt.GameTheory.Regret
