/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteProbability
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Shared-prefix gradients under group weights

Group-based policy optimization methods such as GRPO train a language model on a group of
responses $o_1, \dots, o_G$ to one prompt $x$, through a clipped surrogate objective whose terms
weight token-level ratios $s_{i,t}(\theta)$ by coefficients $\alpha_{i,t}$ and by the
group-centred advantages $A_i = r_i - \frac1G \sum_j r_j$ of the rewards $r_i$. At a point where
every term is strictly inside its unclipped branch, the gradient of the advantage part of the
surrogate is a sum of score functions $\nabla_\theta \log \pi_\theta(o_{i,t} \mid x, o_{i,<t})$
weighted by $\omega_{i,t} A_i$, with $\omega_{i,t} = \alpha_{i,t} s_{i,t}(\theta)$. On a prefix
shared by several responses the score functions coincide, so the prefix receives its score
functions times the weighted sum $\sum_i \omega_{i,t} A_i$: this vanishes for weights that do not
depend on the response when the whole group shares the prefix, as the centred advantages sum to
zero, but not in general, for instance for the length weights $\alpha_{i,t} = 1/|o_i|$ of GRPO's
token average.

## Main results

* `sharedPrefix_gradient`: the centred advantages sum to $0$; at a point where every term is
  strictly inside its unclipped branch, each term equals its unclipped product near the point;
  the advantage part has the gradient
  $\sum_i A_i \sum_t \omega_{i,t} \nabla_\theta \log \pi_\theta(o_{i,t} \mid x, o_{i,<t})$; the
  positions of a shared prefix contribute its score functions times $\sum_i \omega_{i,t} A_i$,
  which is $0$ for weights that do not depend on the response over the whole group; and for every
  group of at least two responses, some rewards and lengths make $\sum_i A_i / |o_i|$ nonzero.

## Implementation notes

* A response is a sequence `o i : ℕ → V` of tokens with a length `L i`, and its positions are
  numbered from `0`: the position `t` of the Lean statement is the token $o_{i,t+1}$ of the
  docstring, whose context is the list of the first `t` tokens.
* The policy is a real function `π θ x c v` of the parameter `θ ∈ ℝ^d`, the prompt `x`, the
  context `c` and the next token `v`, standing for $\pi_\theta(v \mid x, c)$.
* The parameters range over all of $\mathbb R^d$. Every statement is local at the point, so maps
  defined on an open set of parameters containing it are covered once extended to $\mathbb R^d$.
* The weights $\alpha_{i,t}$ and the constants $k_{i,t}$ are any real numbers.
* `clipTerm εlow εup` takes separate lower and upper clipping parameters; for equal ones it is the
  term `Cslib.MachineLearning.PPO.clipTerm` of the PPO clipped surrogate.

## References

* A. Fontana, M. Simoni, G. Rossolini, P. Mori and A. Saracino, *On the Hidden Objective Biases of
  Group-based Reinforcement Learning*, Proceedings of the 64th Annual Meeting of the Association
  for Computational Linguistics (Volume 2: Short Papers), ACL 2026, pages 109–121,
  <https://aclanthology.org/2026.acl-short.11/>: Section 3, equations (1) and (2); Section 4,
  Proposition 1; Appendix B.1 and B.2, equations (12) to (18) and the two cases.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.SharedPrefixGradient

open Filter Topology InnerProductSpace
open MathlibExt.Probability.FiniteProbability (sampleMean sum_sub_sampleMean)
open scoped Gradient

variable {X V : Type*}

-- The term `min (s A) (clip (s, 1 - εlow, 1 + εup) A)` of a group-based surrogate, for a ratio `s`
-- and an advantage `A`, where `clip (u, a, b) = min (max u a) b`.
@[nolint docBlame]
def clipTerm (εlow εup s adv : ℝ) : ℝ :=
  min (s * adv) (min (max s (1 - εlow)) (1 + εup) * adv)

-- The value `π_θ(o_t | x, o_{<t})` at the position `t` of a response `o` to the prompt `x`, for a
-- real function `π θ x c v` standing for the probability of the next token `v` after the prompt `x`
-- and the context `c`; positions are numbered from `0`, and the context of `t` is
-- `o 0, …, o (t - 1)`.
@[nolint docBlame]
def tokenProb {E : Type*} (π : E → X → List V → V → ℝ) (x : X) (o : ℕ → V) (t : ℕ) (θ : E) :
    ℝ :=
  π θ x ((List.range t).map o) (o t)

/-! ### One term -/

private theorem clipTerm_of_pos {εlow εup s adv : ℝ} (hadv : 0 < adv) (hs : s < 1 + εup) :
    clipTerm εlow εup s adv = s * adv :=
  min_eq_left (mul_le_mul_of_nonneg_right (le_min (le_max_left _ _) hs.le) hadv.le)

private theorem clipTerm_of_neg {εlow εup s adv : ℝ} (hadv : adv < 0) (hs : 1 - εlow < s) :
    clipTerm εlow εup s adv = s * adv :=
  min_eq_left (mul_le_mul_of_nonpos_right ((min_le_left _ _).trans (max_le le_rfl hs.le))
    hadv.le)

-- A term strictly inside its unclipped branch at `θ` is its unclipped product near `θ`.
private theorem eventually_clipTerm_eq {F : Type*} [TopologicalSpace F] {f : F → ℝ} {θ : F}
    (hf : ContinuousAt f θ)
    {εlow εup κ adv α : ℝ} (hup : 0 < adv → κ * f θ < 1 + εup)
    (hlow : adv < 0 → 1 - εlow < κ * f θ) :
    (fun θ' => α * clipTerm εlow εup (κ * f θ') adv) =ᶠ[𝓝 θ]
      fun θ' => α * (κ * f θ' * adv) := by
  have hs : ContinuousAt (fun θ' => κ * f θ') θ := continuousAt_const.mul hf
  rcases lt_trichotomy adv 0 with hadv | hadv | hadv
  · filter_upwards [hs.eventually_const_lt (hlow hadv)] with θ' h
    rw [clipTerm_of_neg hadv h]
  · subst hadv
    exact Eventually.of_forall fun θ' => by simp [clipTerm]
  · filter_upwards [hs.eventually_lt_const (hup hadv)] with θ' h
    rw [clipTerm_of_pos hadv h]

section Term

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

-- The gradient of `log ∘ f` at a point where `f` is positive and differentiable.
private theorem gradient_log {f : F → ℝ} {θ : F} (hf : DifferentiableAt ℝ f θ) (hpos : 0 < f θ) :
    ∇ (fun θ' => Real.log (f θ')) θ = (f θ)⁻¹ • ∇ f θ := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_gradient]
  exact hf.hasFDerivAt.log hpos.ne'

-- The gradient of one term strictly inside its unclipped branch.
private theorem hasGradientAt_term {f : F → ℝ} {θ : F} (hf : DifferentiableAt ℝ f θ)
    (hpos : 0 < f θ) {εlow εup κ adv α : ℝ} (hup : 0 < adv → κ * f θ < 1 + εup)
    (hlow : adv < 0 → 1 - εlow < κ * f θ) :
    HasGradientAt (fun θ' => α * clipTerm εlow εup (κ * f θ') adv)
      (adv • ((α * (κ * f θ)) • ∇ (fun θ' => Real.log (f θ')) θ)) θ := by
  refine HasGradientAt.congr_of_eventuallyEq ?_
    (eventually_clipTerm_eq hf.continuousAt hup hlow)
  rw [gradient_log hf hpos, hasGradientAt_iff_hasFDerivAt, map_smul, map_smul, map_smul,
    toDual_gradient, smul_smul, smul_smul]
  have h := ((hf.hasFDerivAt.const_mul κ).mul_const adv).const_mul α
  convert h using 1
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

-- A finite sum of functions with gradients has the sum of the gradients.
private theorem hasGradientAt_sum {ι : Type*} {u : Finset ι} {f : ι → F → ℝ} {g : ι → F} {θ : F}
    (h : ∀ i ∈ u, HasGradientAt (f i) (g i) θ) :
    HasGradientAt (fun θ' => ∑ i ∈ u, f i θ') (∑ i ∈ u, g i) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi => hasGradientAt_iff_hasFDerivAt.1 (h i hi)

end Term

/-! ### The group -/

/-- **Shared-prefix gradients under group weights.** Let $x$ be a prompt and $o_1, \dots, o_G$
responses to it, where $o_i$ has $|o_i|$ tokens $o_{i,1}, \dots, o_{i,|o_i|}$ and $o_{i,<t}$ is the
list of its first $t - 1$ tokens, with real rewards $r_1, \dots, r_G$ and the group-centred
advantages $A_i = r_i - \frac1G \sum_{j=1}^G r_j$. For $\theta \in \mathbb R^d$, let
$\pi_\theta(v \mid x, c)$ be a real number, standing for the probability of the token $v$ after the
prompt $x$ and the list of tokens $c$, and let $\nabla \log \pi_\theta(v \mid x, c)$ be the gradient
at $\theta$ of $\theta' \mapsto \log \pi_{\theta'}(v \mid x, c)$, with $\log$ the natural logarithm.
Let $\alpha_{i,t}$ and $k_{i,t}$ be real numbers that do not depend on $\theta$, let
$s_{i,t}(\theta) = k_{i,t}\, \pi_\theta(o_{i,t} \mid x, o_{i,<t})$, let
$\epsilon_{\mathrm{low}}, \epsilon_{\mathrm{up}} \in \mathbb R$, and write
$\mathrm{clip}(u, a, b) = \min(\max(u, a), b)$. The surrogate is
$J(\theta) = J_A(\theta) - \beta R(\theta)$ for a real $\beta$ and a regularizer $R$, with the
advantage part

$$J_A(\theta) = \sum_{i=1}^{G} \sum_{t=1}^{|o_i|} \alpha_{i,t} \min\bigl(s_{i,t}(\theta) A_i,\
\mathrm{clip}(s_{i,t}(\theta), 1 - \epsilon_{\mathrm{low}}, 1 + \epsilon_{\mathrm{up}}) A_i\bigr).$$

Let $\theta \in \mathbb R^d$ be a point at which each map
$\theta' \mapsto \pi_{\theta'}(o_{i,t} \mid x, o_{i,<t})$ is positive and differentiable, and at
which every term of $J_A$ is strictly inside its unclipped branch:
$s_{i,t}(\theta) < 1 + \epsilon_{\mathrm{up}}$ when $A_i > 0$, and
$s_{i,t}(\theta) > 1 - \epsilon_{\mathrm{low}}$ when $A_i < 0$. Write
$\omega_{i,t} = \alpha_{i,t} s_{i,t}(\theta)$, and
$g_{i,t} = \nabla \log \pi_\theta(o_{i,t} \mid x, o_{i,<t})$ for the score function of the
position $t$ of $o_i$. Then:

* $\sum_{i=1}^G A_i = 0$;
* for every $i$ and $t \le |o_i|$, the term of $(i, t)$ in $J_A(\theta')$ equals
  $\alpha_{i,t} s_{i,t}(\theta') A_i$ for every $\theta'$ in a neighbourhood of $\theta$;
* $J_A$ has at $\theta$ the gradient $\sum_{i=1}^G A_i \sum_{t=1}^{|o_i|} \omega_{i,t} g_{i,t}$;
* if the responses $o_i$ with $i$ in a set $\tilde G$ of indices have at least $m$ tokens and share
  their first $m$ tokens, $o_{i,t} = y_t$ for $i \in \tilde G$ and $t \le m$, then the contribution
  $\sum_{i \in \tilde G} A_i \sum_{t=1}^{m} \omega_{i,t} g_{i,t}$ of these positions equals
  $\sum_{t=1}^{m} \bigl(\sum_{i \in \tilde G} \omega_{i,t} A_i\bigr) h_t$, where
  $h_t = \nabla \log \pi_\theta(y_t \mid x, y_{<t})$ and $y_{<t}$ is the list
  $y_1, \dots, y_{t-1}$;
* if every response has at least $m$ tokens and they share their first $m$ tokens, and
  $\omega_{i,t}$ does not depend on $i$ for $t \le m$, then this contribution of the whole group is
  $0$;
* for every number $n \ge 2$ of responses, some rewards and some lengths $|o_1|, \dots, |o_n| \ge 1$
  give $\sum_{i=1}^n A_i / |o_i| \ne 0$: the weighted sum $\sum_i \omega_{i,t} A_i$ of the length
  weights $\alpha_{i,t} = 1/|o_i|$ at a point where every ratio $s_{i,t}(\theta)$ is $1$.

Source: A. Fontana, M. Simoni, G. Rossolini, P. Mori and A. Saracino, "On the Hidden Objective
Biases of Group-based Reinforcement Learning", Proceedings of the 64th Annual Meeting of the
Association for Computational Linguistics (Volume 2: Short Papers), ACL 2026, pages 109–121,
https://aclanthology.org/2026.acl-short.11/, Section 3, equations (1) and (2), Proposition 1 of
Section 4 and Appendix B.1 and B.2, equations (12) to (18), which take the constants $k_{i,t}$
independent of $\theta$ and the weights $\alpha_{i,t}$ as coefficients outside the gradient,
derive the gradient where the unclipped term is active, and say that the shared-prefix terms
cancel for constant weights over the whole group and generally do not for weights that depend on
the response, such as weights proportional to $1/|o_i|$; here the weights and constants are any
real numbers, and the neighbourhood statement, the nonzero example and the proof are derived
here. -/
theorem sharedPrefix_gradient {d G : ℕ} (π : EuclideanSpace ℝ (Fin d) → X → List V → V → ℝ)
    (x : X) (o : Fin G → ℕ → V) (L : Fin G → ℕ) (r : Fin G → ℝ) (α κ : Fin G → ℕ → ℝ)
    (εlow εup : ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hπ : ∀ i, ∀ t < L i, 0 < tokenProb π x (o i) t θ ∧
      DifferentiableAt ℝ (tokenProb π x (o i) t) θ)
    (hclip : ∀ i, ∀ t < L i,
      (0 < r i - sampleMean r → κ i t * tokenProb π x (o i) t θ < 1 + εup) ∧
        (r i - sampleMean r < 0 → 1 - εlow < κ i t * tokenProb π x (o i) t θ)) :
    ∑ i, (r i - sampleMean r) = 0 ∧
    (∀ i, ∀ t < L i,
      (fun θ' => α i t * clipTerm εlow εup (κ i t * tokenProb π x (o i) t θ') (r i - sampleMean r))
        =ᶠ[𝓝 θ] fun θ' => α i t * (κ i t * tokenProb π x (o i) t θ' * (r i - sampleMean r))) ∧
    HasGradientAt
      (fun θ' => ∑ i, ∑ t ∈ Finset.range (L i),
        α i t * clipTerm εlow εup (κ i t * tokenProb π x (o i) t θ') (r i - sampleMean r))
      (∑ i, (r i - sampleMean r) • ∑ t ∈ Finset.range (L i),
        (α i t * (κ i t * tokenProb π x (o i) t θ)) •
          ∇ (fun θ' => Real.log (tokenProb π x (o i) t θ')) θ) θ ∧
    (∀ (S : Finset (Fin G)) (y : ℕ → V) (m : ℕ), (∀ i ∈ S, m ≤ L i ∧ ∀ t < m, o i t = y t) →
      ∑ i ∈ S, (r i - sampleMean r) • ∑ t ∈ Finset.range m,
          (α i t * (κ i t * tokenProb π x (o i) t θ)) •
            ∇ (fun θ' => Real.log (tokenProb π x (o i) t θ')) θ =
        ∑ t ∈ Finset.range m,
          (∑ i ∈ S, α i t * (κ i t * tokenProb π x (o i) t θ) * (r i - sampleMean r)) •
            ∇ (fun θ' => Real.log (tokenProb π x y t θ')) θ) ∧
    (∀ (y : ℕ → V) (m : ℕ), (∀ i, m ≤ L i ∧ ∀ t < m, o i t = y t) →
      (∀ t < m, ∀ i j, α i t * (κ i t * tokenProb π x (o i) t θ) =
        α j t * (κ j t * tokenProb π x (o j) t θ)) →
      ∑ i, (r i - sampleMean r) • ∑ t ∈ Finset.range m,
          (α i t * (κ i t * tokenProb π x (o i) t θ)) •
            ∇ (fun θ' => Real.log (tokenProb π x (o i) t θ')) θ = 0) ∧
    ∀ G' : ℕ, 2 ≤ G' → ∃ (r' : Fin G' → ℝ) (L' : Fin G' → ℕ), (∀ i, 1 ≤ L' i) ∧
      ∑ i, (r' i - sampleMean r') / L' i ≠ 0 := by
  -- The shared prefix: the positions `t < m` of the responses in `S` have the tokens and the
  -- contexts of `y`.
  have hprefix : ∀ (S : Finset (Fin G)) (y : ℕ → V) (m : ℕ),
      (∀ i ∈ S, m ≤ L i ∧ ∀ t < m, o i t = y t) →
      ∑ i ∈ S, (r i - sampleMean r) • ∑ t ∈ Finset.range m,
          (α i t * (κ i t * tokenProb π x (o i) t θ)) •
            ∇ (fun θ' => Real.log (tokenProb π x (o i) t θ')) θ =
        ∑ t ∈ Finset.range m,
          (∑ i ∈ S, α i t * (κ i t * tokenProb π x (o i) t θ) * (r i - sampleMean r)) •
            ∇ (fun θ' => Real.log (tokenProb π x y t θ')) θ := by
    intro S y m hS
    have hg : ∀ i ∈ S, ∀ t ∈ Finset.range m,
        ∇ (fun θ' => Real.log (tokenProb π x (o i) t θ')) θ =
          ∇ (fun θ' => Real.log (tokenProb π x y t θ')) θ := by
      intro i hi t ht
      have ht' := Finset.mem_range.1 ht
      have hl : (List.range t).map (o i) = (List.range t).map y :=
        List.map_congr_left fun j hj => (hS i hi).2 j ((List.mem_range.1 hj).trans ht')
      simp only [tokenProb, hl, (hS i hi).2 t ht']
    calc ∑ i ∈ S, (r i - sampleMean r) • ∑ t ∈ Finset.range m,
          (α i t * (κ i t * tokenProb π x (o i) t θ)) •
            ∇ (fun θ' => Real.log (tokenProb π x (o i) t θ')) θ
        = ∑ i ∈ S, ∑ t ∈ Finset.range m,
            (α i t * (κ i t * tokenProb π x (o i) t θ) * (r i - sampleMean r)) •
              ∇ (fun θ' => Real.log (tokenProb π x y t θ')) θ := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [hg i hi t ht, smul_smul, mul_comm (r i - sampleMean r)]
      _ = _ := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_smul]
  refine ⟨sum_sub_sampleMean r, fun i t ht => eventually_clipTerm_eq (hπ i t ht).2.continuousAt
      (hclip i t ht).1 (hclip i t ht).2, ?_, hprefix, ?_, ?_⟩
  · -- The gradient of the advantage part.
    have h := hasGradientAt_sum (u := Finset.univ) fun i _ =>
      hasGradientAt_sum (u := Finset.range (L i)) fun t ht =>
      hasGradientAt_term (α := α i t) (hπ i t (Finset.mem_range.1 ht)).2
        (hπ i t (Finset.mem_range.1 ht)).1 (hclip i t (Finset.mem_range.1 ht)).1
        (hclip i t (Finset.mem_range.1 ht)).2
    simpa only [Finset.smul_sum] using h
  · -- Weights that do not depend on the response, over the whole group.
    intro y m hy hω
    rw [hprefix Finset.univ y m fun i _ => hy i]
    refine Finset.sum_eq_zero fun t ht => ?_
    rcases isEmpty_or_nonempty (Fin G) with hG | ⟨⟨i₀⟩⟩
    · simp
    · have hsum : ∑ i, α i t * (κ i t * tokenProb π x (o i) t θ) * (r i - sampleMean r) =
          α i₀ t * (κ i₀ t * tokenProb π x (o i₀) t θ) * ∑ i, (r i - sampleMean r) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hω t (Finset.mem_range.1 ht) i i₀]
      rw [hsum, sum_sub_sampleMean, mul_zero, zero_smul]
  · -- Length weights: two responses of lengths `1` and `2`, with rewards `1` and `-1`.
    intro G' hG'
    obtain ⟨n, rfl⟩ : ∃ n, G' = n + 2 := ⟨G' - 2, by omega⟩
    have h01 : (0 : Fin (n + 2)) ≠ 1 := Fin.zero_ne_one
    refine ⟨fun i => if i = 0 then 1 else if i = 1 then -1 else 0,
      fun i => if i = 0 then 1 else 2, fun i => by dsimp only; split_ifs <;> norm_num, ?_⟩
    have hmean : sampleMean (fun i : Fin (n + 2) => if i = 0 then (1 : ℝ) else
        if i = 1 then -1 else 0) = 0 := by
      rw [MathlibExt.Probability.FiniteProbability.sampleMean_eq_sum_div,
        Fintype.sum_eq_add 0 1 h01 fun i hi => by simp [hi.1, hi.2]]
      simp [h01.symm]
    rw [hmean, Fintype.sum_eq_add 0 1 h01 fun i hi => by simp [hi.1, hi.2]]
    simp [h01.symm]
    norm_num

end Cslib.MachineLearning.SharedPrefixGradient
