/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Spike-sequence controllability of an optogenetic integrate-and-fire pair

A pair of leaky integrate-and-fire neurons driven by one common nonnegative
optogenetic conductance: sequence controllability requires the more leaky neuron to be more
sensitive, and a sensitivity-weighted leak ordering suffices; the synchronizing conductance holds
synchronized voltages together with a common drift that rises exactly under the sufficient
ordering, and the feedback input then carries the synchronized pair to threshold.
-/

@[expose] public section

namespace WantedExt.Biology.SpikeSequenceControllabilityWanted

/-- **Sequence controllability.** A leaky integrate-and-fire pair with leak rates $\alpha_1$ and
$\alpha_2$, light sensitivities $\beta_1$ and $\beta_2$, reversal potential $E$ and spike
threshold $v_T$ is sequence controllable when, for every finite spike sequence
$(s_1,\dots,s_M)$ of neuron labels and every initial voltage pair with $v_k(0) < v_T$,
there is a nonnegative conductance input $g_C(t) \ge 0$ and strictly increasing firing times
$0 = T_0 < T_1 < \dots < T_M$ with voltage segments $v_k(t)$ continuous on each closed
interval $[T_j, T_{j+1}]$ satisfying $\dot{v}_k = -\alpha_k v_k + g_C \beta_k (E - v_k)$
strictly inside, $v_k(t) < v_T$ before each spike, $v_{s_{j+1}}(T_{j+1}) = v_T$ with the other
neuron strictly below $v_T$, and reset to $0$ after firing, starting from the initial pair
at $T_0 = 0$ and continuing from the previous segment except for the neuron that fired. -/
def IsSequenceControllable (α1 α2 β1 β2 E vT : ℝ) : Prop :=
  ∀ (s : List (Fin 2)) (v0 : Fin 2 → ℝ),
    (∀ k, v0 k < vT) →
    ∃ (g : ℝ → ℝ),
      (∀ t, 0 ≤ g t) ∧
      ∃ (M : ℕ) (label : ℕ → Fin 2),
        s = (List.range M).map label ∧
        ∃ (T : ℕ → ℝ) (w : ℕ → Fin 2 → ℝ → ℝ),
          T 0 = 0 ∧
          (∀ j, j < M → T j < T (j + 1)) ∧
          (∀ j, j < M → 0 < T (j + 1)) ∧
          ∀ j, j < M →
            (∀ (k : Fin 2), ContinuousOn (w j k) (Set.Icc (T j) (T (j + 1)))) ∧
            (∀ (k : Fin 2) (t : ℝ), T j < t → t < T (j + 1) →
              HasDerivAt (w j k)
                (-(if k.val = 0 then α1 else α2) * w j k t +
                  g t * (if k.val = 0 then β1 else β2) * (E - w j k t)) t) ∧
            (∀ (k : Fin 2), w j k (T j) =
              (if j = 0 then v0 k else if label (j - 1) = k then 0 else w (j - 1) k (T j))) ∧
            (w j (label j) (T (j + 1)) = vT) ∧
            (∀ (k : Fin 2), k ≠ label j → w j k (T (j + 1)) < vT) ∧
            (∀ (t : ℝ), T j ≤ t → t < T (j + 1) → ∀ (k : Fin 2), w j k t < vT)

/-- **Synchronizing conductance.** $g^*(v^*) =
((\alpha_2-\alpha_1)/(\beta_2-\beta_1))(v^*/(E-v^*))$. When $\beta_1 \ne \beta_2$ and
$v^* \ne E$, this is the common conductance holding the voltage difference stationary when both
neurons share the voltage $v^*$. -/
noncomputable def syncConductance (α1 α2 β1 β2 E : ℝ) (vstar : ℝ) : ℝ :=
  (α2 - α1) / (β2 - β1) * (vstar / (E - vstar))

/-- **Spike-sequence controllability of a heterogeneous optogenetic pair.** Two leaky
integrate-and-fire neurons share one common nonnegative conductance $g_C(t) \ge 0$ with
$\dot{v}_k = -\alpha_k v_k + g_C \beta_k (E - v_k)$ for $k = 1, 2$, spike threshold $v_T$
with $0 < v_T < E$, and reset to $0$; the pair is labelled so that $\alpha_1 > \alpha_2$
with $\alpha_k > 0$ and $\beta_k > 0$. Sequence controllability means every finite label
sequence is produced, from every initial pair with $v_k(0) < v_T$, by some admissible
nonnegative input at strictly increasing firing times with no simultaneous spikes. Then
sequence controllability requires $(\alpha_1-\alpha_2)/(\beta_1-\beta_2) > 0$, that is
$\beta_1 > \beta_2$; and if in addition $(\alpha_1/\beta_1) > (\alpha_2/\beta_2)$ then the pair
is sequence controllable. Moreover, when $\beta_1 > \beta_2$, at every shared voltage $v^*$
with $0 < v^* < E$ the synchronizing conductance
$g^*(v^*) = ((\alpha_2-\alpha_1)/(\beta_2-\beta_1))(v^*/(E-v^*))$ is positive, the two drifts
at $v^*$ under $g^*(v^*)$ are equal, their common value is
$(v^*(\alpha_1\beta_2-\alpha_2\beta_1)/(\beta_1-\beta_2))$, and this value is positive exactly
when $(\alpha_1/\beta_1) > (\alpha_2/\beta_2)$. Finally, when $\beta_1 > \beta_2$ and
$(\alpha_1/\beta_1) > (\alpha_2/\beta_2)$, then for every shared voltage $v^*$ with
$0 < v^* < v_T$ there are a time $T > 0$ and a continuous trajectory $v$ on $[0, T]$ with
$v(0) = v^*$, $v(T) = v_T$ and $v(t) < v_T$ on $[0, T)$, satisfying both neuron equations
under the feedback input $g_C(t) = g^*(v(t))$ strictly inside $(0, T)$. The rest pre-pulse
at $v^* = 0$ is a remark not restated here.

Source: S. Ching, J. T. Ritt, "Control strategies for underactuated neural ensembles driven by
optogenetic stimulation", Frontiers in Neural Circuits 7 (2013) 54, Definitions 1-3, Eq. (1),
Propositions 1-2 with Eqs. (2)-(7), https://doi.org/10.3389/fncir.2013.00054. -/
theorem_wanted pair_sequence_controllability
    (α1 α2 β1 β2 E vT : ℝ)
    (hα1 : 0 < α1) (hα2 : 0 < α2) (hα : α2 < α1)
    (hβ1 : 0 < β1) (hβ2 : 0 < β2)
    (hvT0 : 0 < vT) (hEvT : vT < E) :
    (IsSequenceControllable α1 α2 β1 β2 E vT → (α1 - α2) / (β1 - β2) > 0 ∧ β2 < β1) ∧
    ((β2 < β1 ∧ α1 / β1 > α2 / β2) → IsSequenceControllable α1 α2 β1 β2 E vT) ∧
    (β2 < β1 → ∀ (vstar : ℝ), 0 < vstar → vstar < E →
      0 < syncConductance α1 α2 β1 β2 E vstar ∧
      (-α2 * vstar + syncConductance α1 α2 β1 β2 E vstar * β2 * (E - vstar) =
        -α1 * vstar + syncConductance α1 α2 β1 β2 E vstar * β1 * (E - vstar)) ∧
      (-α1 * vstar + syncConductance α1 α2 β1 β2 E vstar * β1 * (E - vstar) =
        vstar * (α1 * β2 - α2 * β1) / (β1 - β2)) ∧
      (0 < vstar * (α1 * β2 - α2 * β1) / (β1 - β2) ↔ α1 / β1 > α2 / β2)) ∧
    ((β2 < β1 ∧ α1 / β1 > α2 / β2) → ∀ (vstar : ℝ), 0 < vstar → vstar < vT →
      ∃ (T : ℝ), 0 < T ∧ ∃ v : ℝ → ℝ,
        ContinuousOn v (Set.Icc 0 T) ∧
        v 0 = vstar ∧ v T = vT ∧
        (∀ t ∈ Set.Ico 0 T, v t < vT) ∧
        ∀ t ∈ Set.Ioo 0 T, ∀ (k : Fin 2),
          HasDerivAt v (-(if k.val = 0 then α1 else α2) * v t +
            syncConductance α1 α2 β1 β2 E (v t) *
              (if k.val = 0 then β1 else β2) * (E - v t)) t)

end WantedExt.Biology.SpikeSequenceControllabilityWanted
