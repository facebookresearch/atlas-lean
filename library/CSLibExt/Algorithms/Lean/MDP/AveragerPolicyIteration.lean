/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ApproximatePolicyIteration
import Mathlib.Data.Fintype.BigOperators

/-!
# Policy iteration with averagers

Approximate policy iteration evaluates a policy `π` by a function `W_π` on the states and then takes
a policy greedy for `W_π`. Here the evaluation is the fixed point `W_π = F (T_π W_π)` of a map `F`
that is monotone and satisfies `F (V + c) ≤ F V + c` for constants `c ≥ 0`. For `F V = D V` with `D`
nonnegative with row sums at most `1`, an averager, Gordon proves that `F` is non-expansive and that
a non-expansive map composed with a Bellman operator is a contraction, so that it has exactly one
fixed point, and Bertsekas remarks it right after his Proposition 3.1 (see the references); that
such an `F` satisfies the two conditions is not formalized. The settling of the approximate values
and the stopping test are his Proposition 3.1, here for a general such `F`.

* `averagerPolicyIteration`: `F` is non-expansive, `W_π` exists and is unique, a greedy step
  never decreases `W_π`, and along policy iteration the approximate values reach the fixed point
  of `F ∘ T` after at most `|A| ^ |S| - 1` steps. The method can stop at the first policy that is
  greedy for its own approximate value, which comes after at most `|A| ^ |S|` steps; the policies
  themselves may keep changing among tied actions.
* `optimalValue_sub_policyValue_le_of_approxGreedy`: a policy that is greedy, within `ε'`, for an
  estimate `J` within `ε` of its own value loses at most `(2 γ ε + ε') / (1 - γ)`, and a policy
  greedy for its own approximate value, for a non-expansive `F`, loses at most
  `2 γ ‖V^π - F V^π‖ / (1 - γ) ^ 2`.

## References

* D. P. Bertsekas, *Approximate policy iteration: a survey and some new methods*, J. Control Theory
  Appl. 9(3) (2011), 310–335, Section 3, Eq. (43), p. 320, and p. 326, after Proposition 6 (not
  read; unverified); report version LIDS-2833, Section 3.6, Proposition 3.1 and the remark after it,
  p. 33, Eq. (3.3), and Section 4.1.
* G. J. Gordon, *Stable Function Approximation in Dynamic Programming*, Machine Learning Proceedings
  1995, 261–268, Theorems 3.1 and 3.2.
* M. L. Puterman, *Markov Decision Processes*, Theorems 6.4.1 and 6.4.2 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Filter Topology

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : MDP S A ℝ} {γ : ℝ}

omit [Fintype A] [Nonempty A] in
-- A monotone map that moves by at most `c` when a constant `c ≥ 0` is added is non-expansive.
private theorem lipschitzWith_one_of_monotone {F : (S → ℝ) → S → ℝ} (hmono : Monotone F)
    (hc : ∀ (V : S → ℝ) (c : ℝ), 0 ≤ c → ∀ s, F (fun y => V y + c) s ≤ F V s + c) :
    LipschitzWith 1 F := by
  have key : ∀ U V : S → ℝ, ∀ s, F U s - F V s ≤ dist U V := fun U V s => by
    have hle : U ≤ fun y => V y + dist U V := fun y => by
      have := dist_le_pi_dist U V y
      rw [Real.dist_eq] at this
      linarith [le_abs_self (U y - V y)]
    have h1 := hmono hle s
    have h2 := hc V (dist U V) dist_nonneg s
    linarith
  refine LipschitzWith.of_dist_le_mul fun U V => ?_
  rw [NNReal.coe_one, one_mul]
  refine (dist_pi_le_iff dist_nonneg).2 fun s => ?_
  rw [Real.dist_eq, abs_le]
  have h1 := key U V s
  have h2 := key V U s
  rw [dist_comm] at h2
  constructor <;> linarith

omit [Fintype A] [Nonempty A] in
-- A non-expansive map after a policy's Bellman operator is a `γ`-contraction.
private theorem contractingWith_comp_policyBellman (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {F : (S → ℝ) → S → ℝ} (hF : LipschitzWith 1 F) (π : S → A) :
    ContractingWith γ.toNNReal (F ∘ policyBellman M γ π) := by
  have h := policyBellman_contracting hM hγ0 hγ1 π
  exact ⟨h.1, by simpa using hF.comp h.2⟩

-- A non-expansive map after the Bellman operator is a `γ`-contraction.
private theorem contractingWith_comp_bellman (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {F : (S → ℝ) → S → ℝ} (hF : LipschitzWith 1 F) :
    ContractingWith γ.toNNReal (F ∘ bellman M γ) := by
  have h := bellman_contracting hM hγ0 hγ1
  exact ⟨h.1, by simpa using hF.comp h.2⟩

omit [Fintype A] [Nonempty A] in
-- Below its image under a monotone contraction, a function lies below the fixed point.
private theorem le_fixedPoint_of_le {G : (S → ℝ) → S → ℝ} {K : NNReal}
    (hG : ContractingWith K G) (hmono : Monotone G) {V : S → ℝ} (h : V ≤ G V) :
    V ≤ ContractingWith.fixedPoint G hG := by
  have hle : ∀ n, V ≤ G^[n] V := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact h.trans (hmono ih)
  intro s
  exact ge_of_tendsto' (((continuous_apply s).tendsto _).comp (hG.tendsto_iterate_fixedPoint V))
    fun n => hle n s

/-- **Policy iteration with a monotone approximation: the approximate values settle.** Let $S$ and
$\mathcal A$ be finite sets of states and actions, $\mathcal A$ nonempty, with real rewards
$r(s, a)$ and transition probabilities $P(y \mid s, a)$, and let $0 \le \gamma < 1$. For a function
$V$ on the states let $(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_y P(y \mid s, a) V(y)\bigr)$,
and for a deterministic policy $\pi$ let
$(T_\pi V)(s) = r(s, \pi(s)) + \gamma \sum_y P(y \mid s, \pi(s)) V(y)$. A policy $\pi$ is greedy for
$V$ when $T_\pi V = T V$. The value $V^\pi$ of $\pi$ is the fixed point of $T_\pi$, the optimal
value $V^*$ is the fixed point of $T$, and $\lVert V \rVert_\infty = \max_s |V(s)|$, which is $0$
when there is no state. Inequalities between functions hold in every state.

Let $F$ be a map on functions on the states that is monotone ($U \le V$ implies $FU \le FV$)
and satisfies $F(V + c) \le FV + c$ for every function $V$ and every constant $c \ge 0$. Then:
1. $\lVert FU - FV \rVert_\infty \le \lVert U - V \rVert_\infty$ for all functions $U$ and $V$;
2. for every deterministic policy $\pi$ there is exactly one function $W_\pi$ with
   $W_\pi = F T_\pi W_\pi$, the approximate value of $\pi$, and there is exactly one function
   $W^*$ with $W^* = F T W^*$;
3. if $\pi'$ is greedy for $W_\pi$, then $W_\pi \le W_{\pi'}$, and $W_{\pi'} = W_\pi$ exactly
   when $W_\pi = F T W_\pi$;
4. let $\pi_0, \pi_1, \dots$ be deterministic policies and $W_0, W_1, \dots$ functions with
   $W_k = F T_{\pi_k} W_k$ and $\pi_{k+1}$ greedy for $W_k$ for every $k$, and let
   $N = |\mathcal A|^{|S|}$ be the number of deterministic policies. Then $W_k \le W_{k+1}$ for
   every $k$; $W_k = F T W_k$ (so $W_k = W^*$) at every $k$ where $\pi_k$ is greedy for $W_k$,
   and at every $k \ge N - 1$; and $\pi_k$ is greedy for $W_k$ for every $k \ge N$.

So the approximate values increase and reach the fixed point of $FT$ after at most $N - 1$
steps, and the stopping test, that $\pi_k$ be greedy for $W_k$, holds at the latest at $k = N$.
The policies need not settle: when actions tie, the greedy policies may change at every step.
For $F$ the identity, $W_\pi = V^\pi$ and this is exact policy iteration.

Source: D. P. Bertsekas, *Approximate policy iteration: a survey and some new methods*, J. Control
Theory Appl. 9(3) (2011), 310–335 (report version LIDS-2833, whose numbering is used here: Section
3.6, Proposition 3.1 and its proof, and Section 4.1). Items 3 and 4 are Proposition 3.1 for the
discounted problem with the mapping $F$, there for costs to be minimized and an abstract mapping
assumed monotone and with unique fixed points that iteration reaches, which stops the method at the
first policy greedy for its own approximate value. One direction of the equality case of item 3,
that $W_{\pi'} = W_\pi$ implies $W_\pi = F T W_\pi$, and the finiteness argument behind the count
$N - 1$ are in its proof. For $FV = DV$ with a matrix $D$ with nonnegative entries and row sums at
most $1$, item 1 and the existence and uniqueness of $W_\pi$ in item 2 are the remark right after
Proposition 3.1 (report version, p. 33; journal version, p. 326, after Proposition 6 (not read;
unverified)) that such a map is non-expansive in the maximum norm and that its composition with
$T_\pi$ is a contraction. For $F$ the identity, item 3 is the policy improvement theorem and item 4
contains the finite convergence of policy iteration: Puterman, *Markov Decision Processes*, Theorems
6.4.1 and 6.4.2 (not read; unverified). The existence and uniqueness in item 2, of $W^*$ too, follow
from item 1 by G. J. Gordon, *Stable Function Approximation in Dynamic Programming*, Machine
Learning Proceedings 1995, 261–268: a map that does not increase max-norm distances, composed with a
Bellman operator, is a contraction (Theorem 3.1), and the averagers $FV = DV$ are such maps (Theorem
3.2), which is item 1 for them. Derived here: in item 1, that every monotone $F$ with $F(V + c) \le
FV + c$ for every constant $c \ge 0$ is non-expansive, and the other direction of the equality case
of item 3. -/
theorem averagerPolicyIteration (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {F : (S → ℝ) → S → ℝ} (hmono : Monotone F)
    (hc : ∀ (V : S → ℝ) (c : ℝ), 0 ≤ c → ∀ s, F (fun y => V y + c) s ≤ F V s + c) :
    LipschitzWith 1 F ∧
    ((∀ π : S → A, ∃! W : S → ℝ, F (policyBellman M γ π W) = W) ∧
      ∃! W : S → ℝ, F (bellman M γ W) = W) ∧
    (∀ (π π' : S → A) (W W' : S → ℝ), F (policyBellman M γ π W) = W →
      policyBellman M γ π' W = bellman M γ W → F (policyBellman M γ π' W') = W' →
        W ≤ W' ∧ (W' = W ↔ F (bellman M γ W) = W)) ∧
    ∀ (π : ℕ → S → A) (W : ℕ → S → ℝ), (∀ k, F (policyBellman M γ (π k) (W k)) = W k) →
      (∀ k, policyBellman M γ (π (k + 1)) (W k) = bellman M γ (W k)) →
        (∀ k, W k ≤ W (k + 1)) ∧
        (∀ k, policyBellman M γ (π k) (W k) = bellman M γ (W k) → F (bellman M γ (W k)) = W k) ∧
        (∀ k, Fintype.card A ^ Fintype.card S ≤ k + 1 → F (bellman M γ (W k)) = W k) ∧
        ∀ k, Fintype.card A ^ Fintype.card S ≤ k →
          policyBellman M γ (π k) (W k) = bellman M γ (W k) := by
  have hF := lipschitzWith_one_of_monotone hmono hc
  have hC := fun π => contractingWith_comp_policyBellman hM hγ0 hγ1 hF π
  have hCT := contractingWith_comp_bellman hM hγ0 hγ1 hF
  have huniq : ∀ (π : S → A) (W : S → ℝ), F (policyBellman M γ π W) = W →
      W = ContractingWith.fixedPoint _ (hC π) := fun π W h =>
    ContractingWith.fixedPoint_unique (hC π) h
  -- one greedy step
  have hstep : ∀ (π π' : S → A) (W W' : S → ℝ), F (policyBellman M γ π W) = W →
      policyBellman M γ π' W = bellman M γ W → F (policyBellman M γ π' W') = W' →
        W ≤ W' ∧ (W' = W ↔ F (bellman M γ W) = W) := by
    intro π π' W W' hW hg hW'
    have hGmono : Monotone (F ∘ policyBellman M γ π') :=
      hmono.comp fun U V h => policyBellman_mono hM hγ0 π' h
    have hle : W ≤ (F ∘ policyBellman M γ π') W := by
      change W ≤ F (policyBellman M γ π' W)
      rw [hg]
      calc W = F (policyBellman M γ π W) := hW.symm
        _ ≤ F (bellman M γ W) := hmono (policyBellman_le_bellman π W)
    have h1 := le_fixedPoint_of_le (hC π') hGmono hle
    rw [← huniq π' W' hW'] at h1
    refine ⟨h1, fun h => ?_, fun h => ?_⟩
    · rw [h] at hW'
      rw [← hg]
      exact hW'
    · have hW2 : F (policyBellman M γ π' W) = W := by rw [hg]; exact h
      rw [huniq π' W' hW', huniq π' W hW2]
  refine ⟨hF, ⟨fun π => ⟨_, (hC π).fixedPoint_isFixedPt, fun W h => huniq π W h⟩,
    ⟨_, hCT.fixedPoint_isFixedPt, fun W h => hCT.fixedPoint_unique h⟩⟩, hstep,
    fun π W hW hg => ?_⟩
  have hmon : ∀ k, W k ≤ W (k + 1) := fun k =>
    (hstep (π k) (π (k + 1)) (W k) (W (k + 1)) (hW k) (hg k) (hW (k + 1))).1
  have hiff : ∀ k, W (k + 1) = W k ↔ F (bellman M γ (W k)) = W k := fun k =>
    (hstep (π k) (π (k + 1)) (W k) (W (k + 1)) (hW k) (hg k) (hW (k + 1))).2
  -- once a value is a fixed point of `F ∘ T`, it stays one
  have hfwd : ∀ j d, F (bellman M γ (W j)) = W j →
      F (bellman M γ (W (j + d))) = W (j + d) := by
    intro j d h
    induction d with
    | zero => simpa using h
    | succ d ih =>
      rw [← add_assoc, (hiff (j + d)).2 ih]
      exact ih
  -- equal policies have equal values
  have hdet : ∀ i j, π i = π j → W i = W j := fun i j h => by
    have hWi : F (policyBellman M γ (π j) (W i)) = W i := h ▸ hW i
    rw [huniq (π j) (W i) hWi, huniq (π j) (W j) (hW j)]
  have hfix : ∀ k, Fintype.card A ^ Fintype.card S ≤ k + 1 → F (bellman M γ (W k)) = W k := by
    classical
    intro k hk
    by_contra hnot
    have hnj : ∀ j ≤ k, F (bellman M γ (W j)) ≠ W j := by
      intro j hj hfj
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
      rw [hd] at hnot
      exact hnot (hfwd j d hfj)
    have hstrict : ∀ j ≤ k, W (j + 1) ≠ W j := fun j hj h => hnj j hj ((hiff j).1 h)
    have hWmono : Monotone W := monotone_nat_of_le_succ hmon
    have hinj : Function.Injective fun i : Fin (k + 2) => π i := by
      refine Function.Injective.of_lt_imp_ne fun a b hab h => ?_
      have h1 : W a ≤ W (a + 1) := hmon a
      have h2 : W (a + 1) ≤ W b := hWmono (show (a : ℕ) + 1 ≤ b by omega)
      have h3 : W b = W a := hdet _ _ h.symm
      exact hstrict a (by omega) (le_antisymm (h3 ▸ h2) h1)
    have := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, Fintype.card_fun] at this
    omega
  refine ⟨hmon, fun k h => ?_, hfix, fun k hk => ?_⟩
  · rw [← h]
    exact hW k
  · have hpos : 0 < Fintype.card A ^ Fintype.card S := pow_pos Fintype.card_pos _
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [(hiff j).2 (hfix j hk)]
    exact hg j

/-- **A policy greedy for an estimate of its own value.** Let $S$ and $\mathcal A$ be finite sets of
states and actions, $\mathcal A$ nonempty, with real rewards $r(s, a)$ and transition probabilities
$P(y \mid s, a)$, and let $0 \le \gamma < 1$. For a function $V$ on the states let
$(TV)(s) = \max_a \bigl(r(s, a) + \gamma \sum_y P(y \mid s, a) V(y)\bigr)$, and for a deterministic
policy $\pi$ let $(T_\pi V)(s) = r(s, \pi(s)) + \gamma \sum_y P(y \mid s, \pi(s)) V(y)$. A policy
$\pi$ is greedy for $V$ when $T_\pi V = T V$. The value $V^\pi$ of $\pi$ is the fixed point of
$T_\pi$, the optimal value $V^*$ is the fixed point of $T$, and
$\lVert V \rVert_\infty = \max_s |V(s)|$, which is $0$ when there is no state. Inequalities between
functions hold in every state.
1. Let $\pi$ be a deterministic policy, $J$ a function on the states and $\varepsilon$,
   $\varepsilon'$ reals with $|J(s) - V^\pi(s)| \le \varepsilon$ and
   $(T_\pi J)(s) \ge (TJ)(s) - \varepsilon'$ in every state $s$. Then
   $V^*(s) - V^\pi(s) \le (2\gamma\varepsilon + \varepsilon') / (1 - \gamma)$ in every state $s$.
2. Let $F$ be a map on functions on the states with
   $\lVert FU - FV \rVert_\infty \le \lVert U - V \rVert_\infty$ for all $U$ and $V$, and let
   $\pi$ be a deterministic policy and $W$ a function with $W = F T_\pi W$ and $\pi$ greedy for
   $W$. Then $V^*(s) - V^\pi(s) \le 2\gamma \lVert V^\pi - F V^\pi \rVert_\infty / (1 - \gamma)^2$
   in every state $s$.

Item 2 applies to the policy at which policy iteration on approximate values
$W_\pi = F T_\pi W_\pi$ with a monotone $F$ stops, the first $\pi_k$ that is greedy for its own
approximate value. For approximate policy iteration without such a stopping test, the classical
asymptotic bound is $2\gamma\varepsilon / (1 - \gamma)^2$ instead of
$2\gamma\varepsilon / (1 - \gamma)$.

Source: derived here, except that item 1 with $\varepsilon' = 0$ is the error bound for approximate
policy iteration that terminates, of D. P. Bertsekas, *Approximate policy iteration: a survey and
some new methods*, J. Control Theory Appl. 9(3) (2011), 310–335, Section 3, Eq. (43), p. 320 (not
read; unverified). The same bound, with its proof, is Eq. (3.3) of the report version LIDS-2833. The
proof of item 1 is that proof with the error $\varepsilon'$ carried through. -/
theorem optimalValue_sub_policyValue_le_of_approxGreedy (hM : M.Stochastic) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) :
    (∀ (π : S → A) (J : S → ℝ) (ε ε' : ℝ),
      (∀ s, |J s - policyValue M γ hM hγ0 hγ1 π s| ≤ ε) →
      (∀ s, bellman M γ J s - ε' ≤ policyBellman M γ π J s) →
        ∀ s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤
          (2 * γ * ε + ε') / (1 - γ)) ∧
    ∀ (F : (S → ℝ) → S → ℝ), LipschitzWith 1 F → ∀ (π : S → A) (W : S → ℝ),
      F (policyBellman M γ π W) = W → policyBellman M γ π W = bellman M γ W →
        ∀ s, optimalValue M γ hM hγ0 hγ1 s - policyValue M γ hM hγ0 hγ1 π s ≤
          2 * γ * dist (policyValue M γ hM hγ0 hγ1 π) (F (policyValue M γ hM hγ0 hγ1 π)) /
            (1 - γ) ^ 2 := by
  have h1γ : 0 < 1 - γ := by linarith
  refine ⟨fun π J ε ε' hJ hg s => ?_, fun F hF π W hW hg s => ?_⟩
  · set V := policyValue M γ hM hγ0 hγ1 π
    have hε : 0 ≤ ε := (abs_nonneg _).trans (hJ s)
    have hε' : 0 ≤ ε' := by
      have := hg s
      have := policyBellman_le_bellman (M := M) (γ := γ) π J s
      linarith
    have hJ' : ∀ y, |V y - J y| ≤ ε := fun y => by rw [abs_sub_comm]; exact hJ y
    have hTV : ∀ y, policyBellman M γ π V y = V y := fun y =>
      congrFun (policyBellman_policyValue hM hγ0 hγ1 π) y
    -- `T V^π ≤ V^π + 2 γ ε + ε'`, and `V^π = T_π V^π ≤ T V^π`
    have hres : ∀ y, bellman M γ V y - V y ≤ 2 * γ * ε + ε' := fun y => by
      have h1 := (abs_le.1 (abs_bellman_sub_le hM hγ0 hJ' y)).2
      have h2 := hg y
      have h3 := (abs_le.1 (abs_policyBellman_sub_le hM hγ0 π hJ y)).2
      have h4 := hTV y
      linarith
    have hres' : ∀ y, V y - bellman M γ V y ≤ 0 := fun y => by
      have := policyBellman_le_bellman (M := M) (γ := γ) π V y
      have := hTV y
      linarith
    have hd : dist V (bellman M γ V) ≤ 2 * γ * ε + ε' := by
      refine (dist_pi_le_iff (by positivity)).2 fun y => ?_
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hres y, hres' y]
    have hs : optimalValue M γ hM hγ0 hγ1 s - V s ≤ dist V (optimalValue M γ hM hγ0 hγ1) := by
      rw [dist_comm]
      exact (le_abs_self _).trans (by
        rw [← Real.dist_eq]; exact dist_le_pi_dist (optimalValue M γ hM hγ0 hγ1) V s)
    calc optimalValue M γ hM hγ0 hγ1 s - V s ≤ dist V (optimalValue M γ hM hγ0 hγ1) := hs
      _ ≤ dist V (bellman M γ V) / (1 - γ) := dist_optimalValue_le hM hγ0 hγ1 V
      _ ≤ (2 * γ * ε + ε') / (1 - γ) := div_le_div_of_nonneg_right hd h1γ.le
  · set V := policyValue M γ hM hγ0 hγ1 π
    have hTV : policyBellman M γ π V = V := policyBellman_policyValue hM hγ0 hγ1 π
    -- `‖W - V^π‖ ≤ ‖V^π - F V^π‖ / (1 - γ)`
    have hd : dist W V ≤ dist V (F V) / (1 - γ) := by
      rw [le_div_iff₀ h1γ]
      have hc := (policyBellman_contracting hM hγ0 hγ1 π).dist_le_mul W V
      rw [Real.coe_toNNReal γ hγ0, hTV] at hc
      have hF1 := hF.dist_le_mul (policyBellman M γ π W) (policyBellman M γ π V)
      rw [NNReal.coe_one, one_mul, hW, hTV] at hF1
      have htri := dist_triangle W (F V) V
      rw [dist_comm (F V) V] at htri
      nlinarith
    have hJ : ∀ y, |W y - V y| ≤ dist W V := fun y => by
      rw [← Real.dist_eq]; exact dist_le_pi_dist W V y
    have h := (optimalValue_sub_policyValue_le_of_greedy hM hγ0 hγ1 hJ hg s).2
    calc optimalValue M γ hM hγ0 hγ1 s - V s ≤ 2 * γ * dist W V / (1 - γ) := h
      _ ≤ 2 * γ * (dist V (F V) / (1 - γ)) / (1 - γ) := by gcongr
      _ = 2 * γ * dist V (F V) / (1 - γ) ^ 2 := by field_simp

end Cslib.Algorithms.Lean.MarkovDecision
