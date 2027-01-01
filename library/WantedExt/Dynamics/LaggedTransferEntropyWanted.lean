/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.TransferEntropy
public import MathlibExt.InformationTheory.ConditionalMutualInformation
public import MathlibExt.InformationTheory.ConditionalEntropy

/-!
# Lagged transfer entropy and entropy upper bounds

For jointly stationary finite-alphabet processes with possibly different target and source lags,
the lag-$(k,\ell)$ transfer entropy generalizes equal-lag transfer entropy, is monotone in the
source lag, and is bounded above by $H(I_{n+1} \mid I_n^{(k)}) \le \log_2 |\mathcal{A}|$.

## Main results

* `InformationTheory.laggedTransferEntropy_mono_bound`:
  **Lagged transfer entropy is monotone and bounded above**.

## References

* T. Schreiber, "Measuring information transfer", Phys. Rev. Lett. 85 (2000) 461–464, Eq. (4).
* T. Bossomaier, L. Barnett, M. Harré, and J. T. Lizier, *An Introduction to Transfer Entropy*,
  Springer, 2016, Chapter 4.
-/

@[expose] public section

namespace InformationTheory

open Real
open scoped ENNReal NNReal

/-- **Lag-$(k, \ell)$ transfer entropy of a finite joint law.** For a probability distribution
$p$ on $A \times A^k \times B^\ell$, the sum over all triples $t = (x, u, v)$ of

$$p(t)\,\log_2 \frac{p(t) / p_{UV}(u, v)}{p_{XU}(x, u) / p_U(u)},$$

where $p_{UV}$, $p_{XU}$ and $p_U$ are the marginal laws of $(u, v)$, $(x, u)$ and $u$. The
arithmetic is in the reals, where a quotient by $0$ is $0$ and $\log_2 0 = 0$. -/
noncomputable def laggedTransferEntropy {α β : Type*} [Fintype α] [Fintype β] {k ℓ : ℕ}
    (p : PMF (α × (Fin k → α) × (Fin ℓ → β))) : ℝ :=
  ∑ t, (p t).toReal * logb 2 ((p t).toReal / ((p.map fun s ↦ s.2) t.2).toReal /
    (((p.map fun s ↦ (s.1, s.2.1)) (t.1, t.2.1)).toReal / ((p.map fun s ↦ s.2.1) t.2.1).toReal))

/-- **Lagged transfer entropy is monotone and bounded above.** Let $(I_n)$ and $(J_n)$ be jointly
stationary processes with values in finite alphabets $A$ and $B$, with target lag $k \ge 1$ and
source lag $\ell \ge 1$ (possibly different). Write $I_n^{(k)}$ for the target history and
$J_n^{(\ell)}$ for the source history, newest first. The lag-$(k,\ell)$ transfer entropy from $J$
to $I$, in bits, is the conditional mutual information $I(I_{n+1}; J_n^{(\ell)} \mid I_n^{(k)})$; it
equals equal-lag transfer entropy when $k = \ell$, is monotone in the source lag $\ell$, and is
bounded above by $H(I_{n+1} \mid I_n^{(k)}) \le \log_2 |A|$.

In Lean, $p$ is the joint law of $(I_{n+1}, I_n^{(k)}, J_n^{(\ell)})$; joint stationarity makes it
independent of $n$, and no stationarity hypothesis is imposed on $p$ itself. Finiteness is via
`Fintype`; `Nonempty A` supplies $|A| \ge 1$ for the $\log_2 |A|$ bound.

Source: T. Schreiber, *Measuring Information Transfer*, Phys. Rev. Lett. 85 (2000), 461–464,
Eq. (4).

Source: T. Bossomaier, L. Barnett, M. Harré, and J. T. Lizier, *An Introduction to Transfer
Entropy*, Springer, 2016, Chapter 4. -/
theorem_wanted laggedTransferEntropy_mono_bound {α β : Type*} [Fintype α] [Fintype β] [Nonempty α]
    {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (p : PMF (α × (Fin k → α) × (Fin ℓ → β))) :
  laggedTransferEntropy p =
    finiteConditionalMutualInformation (p.map fun t ↦ (t.1, t.2.2, t.2.1)) ∧
  (∀ (k' : ℕ) (hk' : 1 ≤ k') (q : PMF (α × (Fin k' → α) × (Fin k' → β))),
    laggedTransferEntropy q = transferEntropy q) ∧
  (∀ (ℓ' : ℕ) (hℓ' : 1 ≤ ℓ') (hle : ℓ' ≤ ℓ),
    laggedTransferEntropy
      (p.map fun t ↦ (t.1, t.2.1, fun i : Fin ℓ' ↦ t.2.2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)) ≤
      laggedTransferEntropy p) ∧
  laggedTransferEntropy p ≤ finiteConditionalEntropy (p.map fun t ↦ (t.2.1, t.1)) ∧
  finiteConditionalEntropy (p.map fun t ↦ (t.2.1, t.1)) ≤ logb 2 (Fintype.card α : ℝ)

end InformationTheory
