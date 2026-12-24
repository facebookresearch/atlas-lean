/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib
public import CSLibExt.Computability.Decidability.GroupSubsetMembership

namespace WantedExt.GroupTheory.ExponentialEquationCyclicProductReductionWanted

public section

set_option autoImplicit false

/-- **Reduction from integer exponential equations to cyclic-product membership.** Let $G$ be a
group with a fixed finite generating set $\Sigma$, let $\ell \ge 1$ be an integer, and let
$g_1,\ldots,g_\ell \in G$. Let $x_1,\ldots,x_\ell$ be formal variables that may repeat, and put
$X = \{x_1,\ldots,x_\ell\}$. In the additive group $\mathbb{Z}^\ell$, let $e_i$ be the vector with
a $1$ at position $i$ and zeros elsewhere. In $G \times \mathbb{Z}^\ell$, with coordinatewise
operations, put $u_x = (1,\sum_{1 \le i \le \ell,\,x_i=x} e_i)$ for $x \in X$ and
$v_i = (g_i,-e_i)$ for $1 \le i \le \ell$, where $1$ denotes the identity of $G$. For every
$g \in G$, there exists a map $\nu : X \to \mathbb{Z}$ with
$g_1^{\nu(x_1)} \cdots g_\ell^{\nu(x_\ell)} = g$ if and only if $(g,0)$ belongs to the ordered
product $(\prod_{x \in X} \langle u_x\rangle) \langle v_1\rangle \cdots \langle v_\ell\rangle$,
the set of ordered products with one element from each factor, the factors indexed by $X$ in any
order and the position factors in increasing order. For fixed bases and variables, the input to
the source problem is a word over $\Sigma$ and its formal inverses representing $g$, and the
question is whether the equation has an integer solution. With the finite generating set
$\Sigma' = \{(s,0) : s \in \Sigma\} \cup \{(1,e_i) : 1 \le i \le \ell\}$ for the target group,
replacing each generator letter $s$ by the letter for $(s,0)$ and each inverse letter by the
corresponding formal inverse computes a word over $\Sigma'$ representing $(g,0)$; this translation
is computable, and an input word is a yes-instance exactly when the element represented by its
output word lies in the fixed product above, so it is a many-one reduction.

Source: D. König, M. Lohrey and G. Zetzsche, "Knapsack and subset sum problems in nilpotent,
polycyclic, and co-context-free groups", in Algebra and Computer Science, Contemporary Mathematics
677, American Mathematical Society (2016), 129–144, doi:10.1090/conm/677/13625; arXiv:1507.05145v1,
Section 6.2, construction immediately preceding Theorem 6.4, pp. 11–12. -/
theorem_wanted exponential_equation_cyclic_product_reduction
    {G : Type*} [Group G]
    {n : ℕ} (φ : FreeGroup (Fin n) →* G) (hφ : Function.Surjective φ)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (g : Fin ℓ → G)
    {V : Type*} [DecidableEq V] (x : Fin ℓ → V) :
    let H := G × Multiplicative (Fin ℓ → ℤ);
    let u : V → H := fun v =>
      (1, Multiplicative.ofAdd (∑ i : Fin ℓ, if x i = v then Pi.single i 1 else 0));
    let v : Fin ℓ → H := fun i => (g i, Multiplicative.ofAdd (-(Pi.single i 1)));
    let X : Finset V := Finset.univ.image x;
    let XProd : Set H :=
      { y | ∃ f : V → H, (∀ v ∈ X, f v ∈ Subgroup.zpowers (u v)) ∧ y = (X.toList.map f).prod };
    let PosProd : Set H :=
      { z | ∃ k : Fin ℓ → ℤ, z = (List.ofFn (fun i => (v i) ^ (k i))).prod };
    let S : Set H := { y | ∃ a b : H, a ∈ XProd ∧ b ∈ PosProd ∧ y = a * b };
    let psi : FreeGroup (Fin (n + ℓ)) →* H :=
      FreeGroup.lift (Fin.addCases (fun i : Fin n => (φ (FreeGroup.of i), 1))
        (fun i : Fin ℓ => (1, Multiplicative.ofAdd (Pi.single i 1))));
    let translate : List (Fin n × Bool) → List (Fin (n + ℓ) × Bool) :=
      fun w => w.map (fun p => (Fin.castAdd ℓ p.1, p.2));
    let solves : G → Prop :=
      fun g0 => ∃ ν : V → ℤ, (List.ofFn (fun i => (g i) ^ (ν (x i)))).prod = g0;
    (∀ g0 : G, solves g0 ↔ (g0, Multiplicative.ofAdd 0) ∈ S) ∧
    Function.Surjective psi ∧
    Computable translate ∧
    (∀ w : List (Fin n × Bool),
      psi (FreeGroup.mk (translate w)) = (φ (FreeGroup.mk w), Multiplicative.ofAdd 0)) ∧
    (∀ w : List (Fin n × Bool),
      solves (φ (FreeGroup.mk w)) ↔
        Cslib.Decidability.GroupSubsetMembership.subsetMembership psi S (translate w))

end

end WantedExt.GroupTheory.ExponentialEquationCyclicProductReductionWanted
