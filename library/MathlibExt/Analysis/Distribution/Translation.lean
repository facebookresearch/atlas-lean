/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import MathlibExt.Analysis.Distribution.Scaling

/-!
# Translation of a scalar distribution

A scalar distribution is translated by letting it act on tests translated the other way.

## Main definitions

* `translate`: the translate of a distribution by a vector, for complex-valued tests on a real
  normed space.

## Main statements

* `translate_apply`: its value on a test.
* `translate_zero`: translation by zero does nothing.

## References

* [V. Ivrii, *Partial Differential Equations* (§11.1.2, Definition 11.1.3, p. 331, and §11.1.3,
  Definition 11.1.6, (11.1.7), p. 333)][ivrii2021pde]
-/

@[expose] public section

open TopologicalSpace
open scoped Distributions

namespace MathlibExt.Analysis.Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Translation of a scalar distribution.** Let $E$ be a real normed space, for instance
$E = \mathbb{R}^d$ with $d \ge 1$, and let $\mathcal{D}(E) = C_c^\infty(E; \mathbb{C})$ be the space
of smooth compactly supported tests with its canonical LF topology. A scalar distribution on $E$ is
a continuous complex-linear functional on $\mathcal{D}(E)$. For a distribution $u$ on $E$ and
$a \in E$, the translate $u(\cdot - a)$ is the distribution that acts on each test $\varphi$ by

$$\langle u(\cdot - a), \varphi \rangle = \langle u, x \mapsto \varphi(x + a) \rangle.$$

Source: [V. Ivrii, *Partial Differential Equations* (§11.1.2, Definition 11.1.3, p. 331, and
§11.1.3, Definition 11.1.6, (11.1.7), p. 333)][ivrii2021pde], for distributions on
$\mathbb{R}^d$. -/
noncomputable def translate (a : E) (u : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] ℂ) :
    𝓓((⊤ : Opens E), ℂ) →L[ℂ] ℂ where
  toFun φ := u (TestFunction.affinePrecomp (.refl ℝ E) a φ)
  map_add' φ ψ := by
    rw [← map_add]
    exact congrArg u (map_add (TestFunction.affinePrecompCLM (.refl ℝ E) a) φ ψ)
  map_smul' c φ := by
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg u (by ext x; rfl)
  cont := u.continuous.comp (TestFunction.affinePrecompCLM (.refl ℝ E) a).continuous

-- The translate by `a` acts on a test `φ` as the distribution acts on `x ↦ φ (x + a)`.
@[simp]
theorem translate_apply (a : E) (u : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] ℂ) (φ : 𝓓((⊤ : Opens E), ℂ)) :
    translate a u φ = u (TestFunction.affinePrecomp (.refl ℝ E) a φ) :=
  rfl

-- The translate by zero is the distribution itself.
@[simp]
theorem translate_zero (u : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] ℂ) : translate 0 u = u := by
  ext φ
  exact congrArg u (TestFunction.affinePrecompCLM_refl φ)

end MathlibExt.Analysis.Distribution
