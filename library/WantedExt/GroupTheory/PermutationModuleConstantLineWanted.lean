/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RepresentationTheory.Basic
public import MathlibExt.RepresentationTheory.PermutationModuleLoewySeries

@[expose] public section

namespace WantedExt.GroupTheory.PermutationModuleConstantLineWanted

open scoped BigOperators
open MathlibExt.Algebra.PermutationModuleLoewySeriesKourovka8Problem49Wanted (permAct)

/-- **The constant line and its augmentation complement.** Let a finite group $G$ act on a
nonempty finite set $X$. Realize $\mathbb C[X]$ as $X \to \mathbb C$, with
$(g \cdot f)(x) = f(g^{-1} \cdot x)$. The constant-one function $\sum_{x \in X} e_x$ spans a
line $L$, and $c \mapsto (x \mapsto c)$ is a complex-linear equivalence from $\mathbb C$ to $L$
intertwining the trivial representation with this action. The augmentation submodule $A$ consists
exactly of the functions $f$ with $\sum_{x \in X} f(x) = 0$, is $G$-invariant, and satisfies
$\mathbb C[X] = L \oplus A$.

Sources: D. Chua, [Part II — Representation Theory](
https://dec41.user.srcf.net/notes/II_L/representation_theory.pdf),
Lent 2016, notes based on lectures by S. Martin, §7, p. 32; A. Singh, Representation Theory of
Finite Groups, arXiv:1001.0462v2, Exercise 12.14(3), p. 61 (not read; unverified). -/
public theorem_wanted permutationModuleConstantLine_isCompl_augmentation
    (G : Type*) [Group G] [Finite G]
    (X : Type*) [Fintype X] [Nonempty X] [MulAction G X] :
    let constantLine : Submodule ℂ (X → ℂ) :=
      Submodule.span ℂ {fun _ : X => (1 : ℂ)}
    let augmentation : Submodule ℂ (X → ℂ) :=
      LinearMap.ker (∑ x : X, (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ))
    (∃ e : ℂ ≃ₗ[ℂ] constantLine,
      (∀ c : ℂ, (e c : X → ℂ) = fun _ : X => c) ∧
      ∀ (g : G) (c : ℂ),
        permAct g (e c : X → ℂ) =
          (e (Representation.trivial ℂ G ℂ g c) : X → ℂ)) ∧
    (∀ f : X → ℂ, f ∈ augmentation ↔ ∑ x : X, f x = 0) ∧
    (∀ (g : G) (f : X → ℂ), f ∈ augmentation → permAct g f ∈ augmentation) ∧
    IsCompl constantLine augmentation

end WantedExt.GroupTheory.PermutationModuleConstantLineWanted
