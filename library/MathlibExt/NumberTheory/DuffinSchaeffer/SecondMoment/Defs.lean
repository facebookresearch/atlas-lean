/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.Basic

/-!
# The second moment bound: definitions and the statements of the proof's steps

This file fixes the objects and intermediate statements of the proof of the second moment
bound of D. Koukoulopoulos and J. Maynard (*On the Duffin–Schaeffer conjecture*, Ann. of
Math. 192 (2020), 251–307, Proposition 5.4), following M. Hauke-Treuer, S. Vazquez and A. Walker
(*Proving the Duffin–Schaeffer conjecture without GCD graphs*, arXiv:2404.15123v2). We specialise
their Theorem 1.7 to the multiplicative functions $f = g = \varphi$ and to the exponent
$\varepsilon = 1/4$, so that $\frac12 + \varepsilon = \frac34$, $q = 4$ and $q' = 4/3$.

* `phiWeight`, `measV`, `measE` are the weights $\mu^{\varphi}_{\psi}$ of their Definition 1.5.
* `dGcd ψ θ v w` is $D_{\psi,\theta}(v, w)$ and `Admissible` collects the hypotheses of their
  Theorem 1.7 (with the set $\mathcal{E}^{t,C}_{\psi,\theta}$ of their Definition 1.6).
* `primesOf V W` is the set $\mathcal{P}_{\psi,\theta}$ and `boundExponent p0 V W` is
  $P_{\psi,\theta}$.
* `PairMeasureBound` is their Theorem 1.7 in this specialisation.
* `DecayStatement` is a form of their Lemma 3.2, `BilinearStatement` their Lemma 3.1,
  `MinimalCounterexampleStructure` and `NoStructuredNearCounterexample` their Propositions 2.1
  and 2.2, with the three properties `IsNearCounterexample`, `IsCombinatoriallyStructured` and
  `IsArithmeticallyStructured` of Proposition 2.1.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment

open Finset Real

/-- **The weight $\mu^{\varphi}_{\psi}(v)$.** $\mu^{\varphi}_{\psi}(v) = \varphi(v)\psi(v)/v$
(Hauke-Treuer–Vazquez–Walker, Definition 1.5, with $f = \varphi$). -/
noncomputable def phiWeight (ψ : ℕ → ℝ) (v : ℕ) : ℝ :=
  Nat.totient v * ψ v / v

/-- **The weight of a finite set.** $\mu^{\varphi}_{\psi}(V) = \sum_{v \in V} \varphi(v)\psi(v)/v$
(Hauke-Treuer–Vazquez–Walker, Definition 1.5). -/
noncomputable def measV (ψ : ℕ → ℝ) (V : Finset ℕ) : ℝ :=
  ∑ v ∈ V, phiWeight ψ v

/-- **The weight of a finite set of pairs.**
$\mu^{\varphi,\varphi}_{\psi,\theta}(\mathcal{E}) = \sum_{(v, w) \in \mathcal{E}}
\mu^{\varphi}_{\psi}(v)\mu^{\varphi}_{\theta}(w)$ (Hauke-Treuer–Vazquez–Walker, Definition 1.5). -/
noncomputable def measE (ψ θ : ℕ → ℝ) (E : Finset (ℕ × ℕ)) : ℝ :=
  ∑ e ∈ E, phiWeight ψ e.1 * phiWeight θ e.2

section Weights

variable {ψ θ : ℕ → ℝ}

/-- If $\psi \ge 0$, then $\mu^{\varphi}_{\psi}(v) \ge 0$. -/
theorem phiWeight_nonneg (hψ : ∀ n, 0 ≤ ψ n) (v : ℕ) : 0 ≤ phiWeight ψ v := by
  unfold phiWeight; have := hψ v; positivity

/-- If $\psi \ge 0$, then $\mu^{\varphi}_{\psi}(V) \ge 0$. -/
theorem measV_nonneg (hψ : ∀ n, 0 ≤ ψ n) (V : Finset ℕ) : 0 ≤ measV ψ V :=
  sum_nonneg fun v _ ↦ phiWeight_nonneg hψ v

/-- If $\psi \ge 0$ and $V \subseteq V'$, then $\mu^{\varphi}_{\psi}(V) \le
\mu^{\varphi}_{\psi}(V')$. -/
theorem measV_mono (hψ : ∀ n, 0 ≤ ψ n) {V V' : Finset ℕ} (h : V ⊆ V') :
    measV ψ V ≤ measV ψ V' :=
  sum_le_sum_of_subset_of_nonneg h fun v _ _ ↦ phiWeight_nonneg hψ v

/-- If $\psi, \theta \ge 0$, then $\mu^{\varphi,\varphi}_{\psi,\theta}(\mathcal{E}) \ge 0$. -/
theorem measE_nonneg (hψ : ∀ n, 0 ≤ ψ n) (hθ : ∀ n, 0 ≤ θ n) (E : Finset (ℕ × ℕ)) :
    0 ≤ measE ψ θ E :=
  sum_nonneg fun _ _ ↦ mul_nonneg (phiWeight_nonneg hψ _) (phiWeight_nonneg hθ _)

/-- If $\psi, \theta \ge 0$ and $\mathcal{E} \subseteq \mathcal{F}$, then
$\mu^{\varphi,\varphi}_{\psi,\theta}(\mathcal{E}) \le
\mu^{\varphi,\varphi}_{\psi,\theta}(\mathcal{F})$. -/
theorem measE_mono (hψ : ∀ n, 0 ≤ ψ n) (hθ : ∀ n, 0 ≤ θ n) {E F : Finset (ℕ × ℕ)}
    (h : E ⊆ F) : measE ψ θ E ≤ measE ψ θ F :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦
    mul_nonneg (phiWeight_nonneg hψ _) (phiWeight_nonneg hθ _)

/-- If $\psi, \theta \ge 0$ and $\mathcal{E} \subseteq V \times W$, then
$\mu^{\varphi,\varphi}_{\psi,\theta}(\mathcal{E}) \le
\mu^{\varphi}_{\psi}(V)\,\mu^{\varphi}_{\theta}(W)$. -/
theorem measE_le_mul_of_subset (hψ : ∀ n, 0 ≤ ψ n) (hθ : ∀ n, 0 ≤ θ n) {E : Finset (ℕ × ℕ)}
    {V W : Finset ℕ} (h : E ⊆ V ×ˢ W) : measE ψ θ E ≤ measV ψ V * measV θ W := by
  calc measE ψ θ E ≤ measE ψ θ (V ×ˢ W) := measE_mono hψ hθ h
    _ = measV ψ V * measV θ W := by
      simp only [measE, measV, sum_product, sum_mul_sum]

end Weights

/-- **The quantity $D_{\psi,\theta}(v, w)$.**
$D_{\psi,\theta}(v, w) = \max(w\psi(v), v\theta(w))/\gcd(v, w)$ (Hauke-Treuer–Vazquez–Walker,
Definition 1.6). -/
noncomputable def dGcd (ψ θ : ℕ → ℝ) (v w : ℕ) : ℝ :=
  max (w * ψ v) (v * θ w) / Nat.gcd v w

/-- **The primes of a pair of finite sets.** The set of primes dividing some element of `V` or
of `W` (the set $\mathcal{P}_{\psi,\theta}$ of Hauke-Treuer–Vazquez–Walker, Theorem 1.7, for
$V = \operatorname{supp}\psi$ and $W = \operatorname{supp}\theta$). -/
def primesOf (V W : Finset ℕ) : Finset ℕ :=
  (V ∪ W).biUnion Nat.primeFactors

/-- **The quantity $P_{\psi,\theta}$.** $P = p_0 + \#(\mathcal{P} \cap [1, p_0])$, where
$\mathcal{P}$ is `primesOf V W` (Hauke-Treuer–Vazquez–Walker, Theorem 1.7). -/
def boundExponent (p0 : ℕ) (V W : Finset ℕ) : ℕ :=
  p0 + ((primesOf V W).filter (· ≤ p0)).card

/-- **Admissible data for Theorem 1.7.** The functions $\psi, \theta$ are nonnegative, the finite
sets `V`, `W` do not contain $0$, $t \ge 1$, and every pair $(v, w) \in \mathcal{E}$ lies in
$V \times W$ and satisfies $D_{\psi,\theta}(v, w) \le 1$ and $L_t(v, w) \ge C$, that is,
$\mathcal{E} \subseteq \mathcal{E}^{t,C}_{\psi,\theta} \cap (V \times W)$
(Hauke-Treuer–Vazquez–Walker, Definition 1.6 and Theorem 1.7). -/
structure Admissible (ψ θ : ℕ → ℝ) (V W : Finset ℕ) (t C : ℝ) (E : Finset (ℕ × ℕ)) :
    Prop where
  /-- $\psi$ is nonnegative. -/
  ψ_nonneg : ∀ n, 0 ≤ ψ n
  /-- $\theta$ is nonnegative. -/
  θ_nonneg : ∀ n, 0 ≤ θ n
  /-- `V` does not contain $0$. -/
  zero_notMem_V : 0 ∉ V
  /-- `W` does not contain $0$. -/
  zero_notMem_W : 0 ∉ W
  /-- $t \ge 1$. -/
  one_le_t : 1 ≤ t
  /-- $\mathcal{E} \subseteq V \times W$. -/
  subset : E ⊆ V ×ˢ W
  /-- $D_{\psi,\theta}(v, w) \le 1$ on $\mathcal{E}$. -/
  dGcd_le : ∀ e ∈ E, dGcd ψ θ e.1 e.2 ≤ 1
  /-- $L_t(v, w) \ge C$ on $\mathcal{E}$. -/
  le_primeSumL : ∀ e ∈ E, C ≤ primeSumL t e.1 e.2

/-- **The bound (1.9).** $\mu(\mathcal{E}) \le B^{P}\,(\mu(V)\mu(W)e^{-Ct})^{3/4}$ with
$P = $ `boundExponent p0 V W` (Hauke-Treuer–Vazquez–Walker, Theorem 1.7, with
$\varepsilon = 1/4$). -/
def BoundHolds (B : ℝ) (p0 : ℕ) (ψ θ : ℕ → ℝ) (V W : Finset ℕ) (t C : ℝ)
    (E : Finset (ℕ × ℕ)) : Prop :=
  measE ψ θ E ≤ B ^ boundExponent p0 V W * (measV ψ V * measV θ W * exp (-(C * t))) ^ (3 / 4 : ℝ)

/-- **Statement of Theorem 1.7** (Hauke-Treuer–Vazquez–Walker, with $f = g = \varphi$ and
$\varepsilon = 1/4$). There is a natural number $p_0$ such that every admissible instance
satisfies $\mu(\mathcal{E}) \le 1000^{P}(\mu(V)\mu(W)e^{-Ct})^{3/4}$, where
$P = p_0 + \#(\mathcal{P} \cap [1, p_0])$. -/
def PairMeasureBound : Prop :=
  ∃ p0 : ℕ, ∀ (ψ θ : ℕ → ℝ) (V W : Finset ℕ) (t C : ℝ) (E : Finset (ℕ × ℕ)),
    Admissible ψ θ V W t C E → BoundHolds 1000 p0 ψ θ V W t C E

/-- **The minimality hypothesis.** The bound (1.9) holds for every admissible instance with the
same $t$ whose sets have fewer primes than `V`, `W` (the minimality of a counterexample in
Hauke-Treuer–Vazquez–Walker, Proposition 2.1). -/
def SmallerHold (B : ℝ) (p0 : ℕ) (V W : Finset ℕ) (t : ℝ) : Prop :=
  ∀ (ψ' θ' : ℕ → ℝ) (V' W' : Finset ℕ) (C' : ℝ) (E' : Finset (ℕ × ℕ)),
    Admissible ψ' θ' V' W' t C' E' → (primesOf V' W').card < (primesOf V W).card →
      BoundHolds B p0 ψ' θ' V' W' t C' E'

/-- **Statement of the decay lemma** (a form of Hauke-Treuer–Vazquez–Walker, Lemma 3.2, for
$q = 4$). Let $(a_i)$, $(b_j)$ be probability vectors and $m$ a probability measure on
$\{0, \dots, n-1\}^2$ with
$m(i, j) \le c_1 \lambda^{|i-j|} (a_i b_j e^{\mathbf{1}_{i \ne j}})^{3/4}$, where
$0 < \lambda < 1$ and $c_1 \le 1$. Then $1 \le c_1 (1 + 2e\lambda/(1-\lambda))$, and there are
absolute constants $A$, $\lambda_0 > 0$ such that, if $\lambda \le \lambda_0$, some $k < n$ has
$\sum_{|i-k| + |j-k| \ge 2} m(i, j) \le A(\lambda^6 + \lambda^5)$. -/
def DecayStatement : Prop :=
  ∃ A lam0 : ℝ, 0 < lam0 ∧
    ∀ (n : ℕ) (a b : ℕ → ℝ) (m : ℕ → ℕ → ℝ) (c₁ lam : ℝ),
      (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) → (∀ i j, 0 ≤ m i j) →
      ∑ i ∈ range n, a i = 1 → ∑ j ∈ range n, b j = 1 →
      ∑ i ∈ range n, ∑ j ∈ range n, m i j = 1 →
      0 < lam → lam < 1 → c₁ ≤ 1 →
      (∀ i < n, ∀ j < n, m i j ≤
        c₁ * lam ^ (i - j + (j - i)) * (a i * b j * (if i = j then 1 else exp 1)) ^ (3 / 4 : ℝ)) →
      1 ≤ c₁ * (1 + 2 * exp 1 * lam / (1 - lam)) ∧
      (lam ≤ lam0 → ∃ k < n,
        ∑ i ∈ range n, ∑ j ∈ range n,
          (if 2 ≤ (i - k + (k - i)) + (j - k + (k - j)) then m i j else 0) ≤
          A * (lam ^ 6 + lam ^ 5))

/-- **Statement of the bilinear upper bound** (Hauke-Treuer–Vazquez–Walker, Lemma 3.1). For
$B \ge 1$, an admissible instance satisfying the minimality hypothesis, a prime $p \in \mathcal{P}$
and $i, j \ge 0$, writing $V_i$, $W_j$ for the elements of `V`, `W` with $p$-adic valuation $i$,
$j$, $\mu(\mathcal{E} \cap (V_i \times W_j)) \le B^{P - \mathbf{1}_{p \le p_0}} p^{-|i-j|/4}
(\mu(V_i)\mu(W_j)e^{-Ct}e^{\mathbf{1}_{i \ne j}})^{3/4}$. -/
def BilinearStatement : Prop :=
  ∀ (B : ℝ) (p0 : ℕ) (ψ θ : ℕ → ℝ) (V W : Finset ℕ) (t C : ℝ) (E : Finset (ℕ × ℕ)),
    1 ≤ B → Admissible ψ θ V W t C E → SmallerHold B p0 V W t →
    ∀ p ∈ primesOf V W, ∀ i j : ℕ,
      measE ψ θ (E.filter fun e ↦ e.1.factorization p = i ∧ e.2.factorization p = j) ≤
        B ^ (boundExponent p0 V W - if p ≤ p0 then 1 else 0) *
          (p : ℝ) ^ (-((i - j + (j - i) : ℕ) : ℝ) / 4) *
          (measV ψ (V.filter fun v ↦ v.factorization p = i) *
            measV θ (W.filter fun w ↦ w.factorization p = j) *
            exp (-(C * t)) * (if i = j then 1 else exp 1)) ^ (3 / 4 : ℝ)

/-- **Property (1) of Proposition 2.1** ($\mathcal{E}'$ is a near counterexample).
$\mu(\mathcal{E}') > \frac12 B^{P} (\mu(V')\mu(W')e^{-Ct})^{3/4}$, where $V'$, $W'$ are the
projections of $\mathcal{E}'$ (Hauke-Treuer–Vazquez–Walker, Proposition 2.1 (1)). -/
def IsNearCounterexample (B : ℝ) (p0 : ℕ) (ψ θ : ℕ → ℝ) (V W : Finset ℕ) (t C : ℝ)
    (E' : Finset (ℕ × ℕ)) : Prop :=
  1 / 2 * B ^ boundExponent p0 V W *
      (measV ψ (E'.image Prod.fst) * measV θ (E'.image Prod.snd) * exp (-(C * t))) ^
        (3 / 4 : ℝ) < measE ψ θ E'

/-- **Property (2) of Proposition 2.1** ($\mathcal{E}'$ is combinatorially structured). For every
$v \in V'$, $\mu(\Gamma(v))\mu(V') \ge \frac34 \mu(\mathcal{E}')$, and for every $w \in W'$,
$\mu(\Gamma(w))\mu(W') \ge \frac34 \mu(\mathcal{E}')$, where $\Gamma$ denotes neighbourhoods in
$\mathcal{E}'$ (Hauke-Treuer–Vazquez–Walker, Proposition 2.1 (2), with $1/q' = 3/4$). -/
def IsCombinatoriallyStructured (ψ θ : ℕ → ℝ) (E' : Finset (ℕ × ℕ)) : Prop :=
  (∀ v ∈ E'.image Prod.fst, 3 / 4 * measE ψ θ E' ≤
      measV θ ((E'.filter fun e ↦ e.1 = v).image Prod.snd) * measV ψ (E'.image Prod.fst)) ∧
    (∀ w ∈ E'.image Prod.snd, 3 / 4 * measE ψ θ E' ≤
      measV ψ ((E'.filter fun e ↦ e.2 = w).image Prod.fst) * measV θ (E'.image Prod.snd))

/-- **Property (3) of Proposition 2.1** ($\mathcal{E}'$ is arithmetically structured). There is
$N \ge 1$ with $|\nu_p(v) - \nu_p(N)| + |\nu_p(w) - \nu_p(N)| \le 1$ for every prime $p$ and
every $(v, w) \in \mathcal{E}'$ (Hauke-Treuer–Vazquez–Walker, Proposition 2.1 (3)). -/
def IsArithmeticallyStructured (E' : Finset (ℕ × ℕ)) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ e ∈ E', ∀ p : ℕ, p.Prime →
    |(e.1.factorization p : ℤ) - N.factorization p| +
      |(e.2.factorization p : ℤ) - N.factorization p| ≤ 1

/-- **Statement of Proposition 2.1** (structure of a minimal counterexample,
Hauke-Treuer–Vazquez–Walker). For all large $p_0$: if an admissible instance satisfies the
minimality hypothesis but not the bound (1.9) with $B = 1000$, then some
$\mathcal{E}' \subseteq \mathcal{E}$ has properties (1), (2) and (3). -/
def MinimalCounterexampleStructure : Prop :=
  ∃ p2 : ℕ, ∀ p0, p2 ≤ p0 →
    ∀ (ψ θ : ℕ → ℝ) (V W : Finset ℕ) (t C : ℝ) (E : Finset (ℕ × ℕ)),
      Admissible ψ θ V W t C E → SmallerHold 1000 p0 V W t →
      ¬ BoundHolds 1000 p0 ψ θ V W t C E →
      ∃ E' ⊆ E, IsNearCounterexample 1000 p0 ψ θ V W t C E' ∧
        IsCombinatoriallyStructured ψ θ E' ∧ IsArithmeticallyStructured E'

/-- **Statement of Proposition 2.2** (resolution of a minimal counterexample,
Hauke-Treuer–Vazquez–Walker). For all large $p_0$: for an admissible instance, no
$\mathcal{E}' \subseteq \mathcal{E}$ with properties (2) and (3) has property (1) with
$B = 1000$. -/
def NoStructuredNearCounterexample : Prop :=
  ∃ p1 : ℕ, ∀ p0, p1 ≤ p0 →
    ∀ (ψ θ : ℕ → ℝ) (V W : Finset ℕ) (t C : ℝ) (E : Finset (ℕ × ℕ)),
      Admissible ψ θ V W t C E → ∀ E' ⊆ E, IsCombinatoriallyStructured ψ θ E' →
        IsArithmeticallyStructured E' →
        ¬ IsNearCounterexample 1000 p0 ψ θ V W t C E'

end MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment
