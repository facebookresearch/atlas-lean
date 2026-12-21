/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Analysis/RademacherEnfloType.lean` (leanprover/lean-eval, revision
38361be884302c7edce1908c4aef8296eb2cb27e), based on
`AnnalsChallenge/AnnalsOfMathematics/2020-192-2-RademacherEnfloType.lean` (v1.0.0).
Copyright (c) 2025 David Ledvinka. All rights reserved.
Copyright 2026 Lean FRO, LLC.
Authors: David Ledvinka (lean-eval submission).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

The adapted portions are the negation of signs, the Rademacher distributions, the discrete
partial derivative, and the definitions of Rademacher type, Enflo type and their constants; the
expectation notation comes from lean-eval's port of `AnnalsChallenge/Notation.lean` (v1.0.0), a
support module that the lean-eval file imports and that ATLAS inlined into
`WantedExt/Analysis/RademacherEnfloTypeWanted.lean`. ATLAS moved these declarations here from
that module with the same names and statements.

Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND,
either express or implied. See the License for the specific language governing permissions
and limitations under the License. lean-eval ships no `NOTICE` file.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Rademacher type and Enflo type: definitions

The Rademacher distribution on $\{-1, 1\}$, the product Rademacher distribution, the discrete
partial derivatives on the Hamming cube, and the Rademacher and Enflo type constants of a real
Banach space, following P. Ivanisvili, R. van Handel and A. Volberg, *Rademacher type and Enflo
type coincide*, Ann. of Math. 192 (2020).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.RademacherEnfloTypeWanted

namespace RademacherEnfloType

open Function MeasureTheory ProbabilityTheory Measure NNReal

open scoped ENNReal

-- `𝔼⁻[t; X ∼ μ]` is the lower Lebesgue integral of `t` over `X` with respect to `μ`.
local notation "𝔼⁻[" t "; " X " ∼ " μ "]" => MeasureTheory.lintegral μ (fun X ↦ ↑t)

-- The negative of a sign is a sign.
theorem neg_mem_signs (x : ({-1, 1} : Set ℤ)) :
    Neg.neg (α := ℤ) (x : ℤ) ∈ ({-1, 1} : Set ℤ) := by
  rcases x.2 with h | h
  · rw [h]
    exact Or.inr (neg_neg (1 : ℤ))
  · have h' : (x : ℤ) = 1 := h
    rw [h']
    exact Or.inl rfl

instance instNegSigns : Neg ({-1, 1} : Set ℤ) where
  neg x := ⟨Neg.neg (α := ℤ) (x : ℤ), neg_mem_signs x⟩

/-- **Rademacher distribution.** The Rademacher distribution is the measure on $\{-1, 1\}$,
viewed as a subset of $\mathbb{Z}$, that gives mass $1/2$ to each of $1$ and $-1$. -/
noncomputable def rademacherDistribution : Measure ({-1, 1} : Set ℤ) :=
  bernoulliMeasure ⟨1, by decide⟩ ⟨-1, by decide⟩ ⟨1 / 2, by norm_num⟩

/-- **Product Rademacher distribution.** For an index type $\iota$, this is the product over
$\iota$ of copies of the Rademacher distribution: the joint law of a family
$(\varepsilon_i)_{i \in \iota}$ of independent Rademacher random variables, as a measure on the
functions $\iota \to \{-1, 1\}$. -/
noncomputable def rademacherProductDistribution (ι : Type*) :
    Measure (ι → ({-1, 1} : Set ℤ)) :=
  infinitePi (fun _ : ι ↦ rademacherDistribution)

/- Let `X` be a Banach space. -/
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Discrete partial derivative on the Rademacher cube.** Let $X$ be a real Banach space, $n$ a
natural number and $f : \{-1, 1\}^n \to X$. For $j \in \{1, \dots, n\}$ and
$\varepsilon = (\varepsilon_1, \dots, \varepsilon_n) \in \{-1, 1\}^n$, the discrete partial
derivative of $f$ in direction $j$ at $\varepsilon$ is
$$
D_j f(\varepsilon) = \frac{1}{2}\bigl(f(\varepsilon) -
f(\varepsilon_1, \dots, -\varepsilon_j, \dots, \varepsilon_n)\bigr),
$$
where only the $j$-th coordinate of $\varepsilon$ is negated in the second term.
-/
noncomputable def D {n : ℕ} (j : Fin n) (f : (Fin n → ({-1, 1} : Set ℤ)) → X)
      (ε : Fin n → ({-1, 1} : Set ℤ)) : X :=
  (1 / (2 : ℝ)) • (f ε - f (update ε j (- ε j)))

/- Let `X` be a Banach space. -/
variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Rademacher type.** Let $X$ be a real Banach space, $C \in [0, \infty]$ and $p$ a real
number. We say that $X$ has Rademacher type $p$ with constant $C$ if for every $n \ge 1$ and all
$x_1, \dots, x_n \in X$,
$$
\mathbb{E}\Bigl\|\sum_{j=1}^n \varepsilon_j x_j\Bigr\|^p \le C^p \sum_{j=1}^n \|x_j\|^p,
$$
where $\varepsilon_1, \dots, \varepsilon_n$ are independent Rademacher random variables. Both
sides are computed in $[0, \infty]$.
-/
def IsRademacherType (C : ℝ≥0∞) (p : ℝ) : Prop :=
  ∀ n ≥ 1, ∀ (x : Fin n → X),
    𝔼⁻[‖ ∑ j : Fin n, ((ε j) : ℝ) • (x j) ‖ₑ ^ p; ε ∼ rademacherProductDistribution (Fin n)]
    ≤ C ^ p * ∑ j : Fin n, ‖ x j ‖ₑ ^ p

/-- **Rademacher type constant.** For a real Banach space $X$ and a real number $p$,
$T^R_p(X)$ is the infimum in $[0, \infty]$ of all $C \in [0, \infty]$ such that $X$ has
Rademacher type $p$ with constant $C$. -/
noncomputable def TR (p : ℝ) : ℝ≥0∞ := sInf {C : ℝ≥0∞ | IsRademacherType X C p}

/-- **Enflo type.** Let $X$ be a real Banach space, $C \in [0, \infty]$ and $p$ a real number. We
say that $X$ has Enflo type $p$ with constant $C$ if for every $n \ge 1$ and every function
$f : \{-1, 1\}^n \to X$,
$$
\mathbb{E}\Bigl\|\frac{f(\varepsilon) - f(-\varepsilon)}{2}\Bigr\|^p \le
C^p \sum_{j=1}^n \mathbb{E}\,\|D_j f(\varepsilon)\|^p,
$$
where $\varepsilon = (\varepsilon_1, \dots, \varepsilon_n)$ is a sequence of independent
Rademacher random variables, $-\varepsilon = (-\varepsilon_1, \dots, -\varepsilon_n)$, and
$D_j f$ is the discrete partial derivative of $f$ in direction $j$. Both sides are computed in
$[0, \infty]$.
-/
def IsEnfloType (C : ℝ≥0∞) (p : ℝ) : Prop :=
    ∀ n ≥ 1, ∀ (f : (Fin n → ({-1, 1} : Set ℤ)) → X),
  𝔼⁻[‖ (1 / (2 : ℝ)) • (f ε - f (- ε)) ‖ₑ ^ p; ε ∼ rademacherProductDistribution (Fin n)]
  ≤ C ^ p * ∑ j : Fin n, 𝔼⁻[‖ D j f ε ‖ₑ ^ p; ε ∼ rademacherProductDistribution (Fin n)]

/-- **Enflo type constant.** For a real Banach space $X$ and a real number $p$, $T^E_p(X)$ is
the infimum in $[0, \infty]$ of all $C \in [0, \infty]$ such that $X$ has Enflo type $p$ with
constant $C$. -/
noncomputable def TE (p : ℝ) : ℝ≥0∞ := sInf {C : ℝ≥0∞ | IsEnfloType X C p}

end RademacherEnfloType

end MathlibExt.Analysis.RademacherEnfloTypeWanted
