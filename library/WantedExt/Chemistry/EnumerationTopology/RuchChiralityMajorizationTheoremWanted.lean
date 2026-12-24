/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.LigandAssignments
public import MathlibExt.Combinatorics.Fundamentals.Partitions
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.BigOperators

/-! # Ruch's chirality majorization theorem -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- **Supported on the assignments of a content.** For a sequence $\lambda$ of $n$ natural
numbers, a complex-valued function $F$ on the maps $\{0, \dots, n-1\} \to \{0, \dots, n-1\}$ is
supported on the assignments of content $\lambda$ if $F(f) = 0$ for every map $f$ that does not
take each value $j$ exactly $\lambda_j$ times.

Source: derived here. -/
def IsSupportedOnContent {n : ℕ} (lam : Fin n → ℕ) (F : (Fin n → Fin n) → ℂ) : Prop :=
  ∀ f, f ∉ contentMaps (Fin n) (Fin n) lam → F f = 0

/-- **Embedding of permutation modules.** For sequences $\lambda$ and $\mu$ of $n$ natural
numbers, there is a complex-linear map $T$ on the functions from the maps
$\{0, \dots, n-1\} \to \{0, \dots, n-1\}$ to $\mathbb{C}$ that sends functions supported on the
assignments of content $\lambda$ to functions supported on those of content $\mu$, is injective on
the former, and commutes on them with the action of every permutation $\sigma$ of
$\{0, \dots, n-1\}$, where $\sigma$ sends $F$ to $f \mapsto F(f \circ \sigma)$.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (6.9, p. 172), for the permutation representation of the symmetric
group on the maps of a given content; its encoding by linear maps on functions on all maps is
derived here. -/
def PermModuleEmbeds (n : ℕ) (lam μ : Fin n → ℕ) : Prop :=
  ∃ T : ((Fin n → Fin n) → ℂ) →ₗ[ℂ] ((Fin n → Fin n) → ℂ),
    (∀ F, IsSupportedOnContent lam F → IsSupportedOnContent μ (T F)) ∧
    (∀ F, IsSupportedOnContent lam F → T F = 0 → F = 0) ∧
    ∀ (σ : Equiv.Perm (Fin n)) F, IsSupportedOnContent lam F →
      T (fun f => F (f ∘ ⇑σ)) = fun f => T F (f ∘ ⇑σ)

open scoped Classical in
/-- **Ruch's chirality majorization theorem.** Let $G$ be a group of permutations of the $n$
sites $\{0, \dots, n-1\}$ of a skeleton and $G^+ \le G$ a subgroup with $|G| = 2|G^+|$ (the
proper rotations). For a partition $\lambda$ of $n$ with parts
$\lambda_0 \ge \lambda_1 \ge \cdots$, padded with zeros to length $n$, the isomers of content
$\lambda$ are the orbits of $G$ on the maps $f$ from the sites to $\{0, \dots, n-1\}$ taking each
value $j$ exactly $\lambda_j$ times, for the action $f \mapsto f \circ g^{-1}$; let
$\chi(\lambda)$ be the number of those orbits containing a map whose stabilizer in $G$ lies in
$G^+$ (the chiral isomers). For the same count with a content $(1, \dots, 1)$ write
$\chi(1^n)$. Then, for all partitions $\lambda$ and $\mu$ of $n$:

1. $\chi(\lambda) = |G|^{-1} \sum_{g \in G} \varepsilon(g)\,N_\lambda(g)$ in $\mathbb{Q}$, where
   $\varepsilon(g)$ is $1$ for $g \in G^+$ and $-1$ otherwise and $N_\lambda(g)$ is the number of
   maps of content $\lambda$ with $f \circ g = f$;
2. there is a complex-linear map on the complex functions on the maps
   $\{0, \dots, n-1\} \to \{0, \dots, n-1\}$ that sends functions vanishing off the maps of
   content $\lambda$ to functions vanishing off the maps of content $\mu$, is injective on the
   former and commutes on them with $F \mapsto (f \mapsto F(f \circ \sigma))$ for every
   permutation $\sigma$, exactly when $\lambda$ dominates $\mu$, that is,
   $\mu_0 + \dots + \mu_{k-1} \le \lambda_0 + \dots + \lambda_{k-1}$ for every $k$;
3. if $\lambda$ dominates $\mu$, then $\chi(\lambda) \le \chi(\mu)$, and in particular
   $\chi(\lambda) > 0$ implies $\chi(\mu) > 0$;
4. $\chi(1^n) = n!/|G|$, and this number is positive.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (Corollary 3.5, p. 157, and Corollary 5.2, p. 163, for (1); 6.9,
the Ruch–Schönhofer theorem, and 6.10–6.11, p. 172, for the existence part of (3)), crediting E.
Ruch and A. Schönhofer, *Theorie der Chiralitätsfunktionen*, Theor. Chim. Acta 19 (1970), 225–287.
The source states the dominance criterion for the irreducible constituents of the permutation
representation. The cited sources do not state the form of (2) for embeddings of permutation
modules, the inequality $\chi(\lambda) \le \chi(\mu)$ in (3) or (4); they are part of the target
statement to prove here. -/
public theorem_wanted ruch_chirality_majorization :
    ∀ (n : ℕ) (G Gp : Subgroup (Equiv.Perm (Fin n))), Gp ≤ G → Nat.card G = 2 * Nat.card Gp →
      let cnt : n.Partition → Fin n → ℕ := fun p j => (p.parts.sort (· ≥ ·)).getD j 0
      let χ : (Fin n → ℕ) → ℕ := fun lam =>
        Nat.card {o : Isomers G (Fin n) (Fin n) lam // ∃ f, Quot.mk _ f = o ∧
          ∀ g : G, (∀ x, (f : Fin n → Fin n) (g⁻¹ • x) = (f : Fin n → Fin n) x) →
            (g : Equiv.Perm (Fin n)) ∈ Gp}
      (∀ p : n.Partition, (χ (cnt p) : ℚ) =
        (Nat.card G : ℚ)⁻¹ * ∑ᶠ g ∈ G, (if g ∈ Gp then (1 : ℚ) else -1) *
          (Nat.card {f : Fin n → Fin n // f ∈ contentMaps (Fin n) (Fin n) (cnt p) ∧
            f ∘ ⇑g = f} : ℚ)) ∧
      (∀ p q : n.Partition, PermModuleEmbeds n (cnt p) (cnt q) ↔ p.Dominates q) ∧
      (∀ p q : n.Partition, p.Dominates q → χ (cnt p) ≤ χ (cnt q)) ∧
      (∀ p q : n.Partition, p.Dominates q → 0 < χ (cnt p) → 0 < χ (cnt q)) ∧
      (χ (fun _ => 1) : ℚ) = (n.factorial : ℚ) / Nat.card G ∧
      0 < χ (fun _ => 1)

end WantedExt.Chemistry.EnumerationTopology
