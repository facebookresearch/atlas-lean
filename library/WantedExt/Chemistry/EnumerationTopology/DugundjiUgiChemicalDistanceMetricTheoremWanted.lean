/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.BondElectronMatrices
public import Mathlib.Algebra.Group.Int.Even

/-! # Dugundji–Ugi chemical distance -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- **Dugundji–Ugi chemical distance theorem.** As stated by M. Wochner, J. Brandt, A. von
Scholley and I. Ugi (below), the target statement to prove here: let $n$ and $N$ be natural
numbers, let
$\mathcal{B}_N$ be the set of symmetric $n \times n$ matrices with entries in $\mathbb{N}$ and
entry sum $N$, and let $\mathrm{el}$ assign an element to each of the $n$ atoms. Call an integer
$n \times n$ matrix a reaction matrix if it is symmetric with entry sum $0$, write
$d(B, E) = \sum_{i,j} |e_{ij} - b_{ij}|$, $(p \cdot B)_{ij} = b_{p^{-1}(i)\,p^{-1}(j)}$ for a
permutation $p$ of the atoms, $\mathfrak{S}$ for the permutations $p$ with
$\mathrm{el} \circ p = \mathrm{el}$, and $d_{\min}(B, E)$ for the least value of
$d(p \cdot B, E)$ over $p \in \mathfrak{S}$. Then, for all $B, E, C \in \mathcal{B}_N$:

1. $E - B$ is a reaction matrix; for every reaction matrix $R$, $B + R$ lies in $\mathcal{B}_N$
   exactly when all its entries are nonnegative; and the reaction matrices contain $0$ and are
   closed under sums and negatives;
2. $d(B, E) = 0$ exactly when $B = E$, $d(B, E) = d(E, B)$,
   $d(B, C) \le d(B, E) + d(E, C)$, and $d(B, E)$ is even;
3. for $p \in \mathfrak{S}$, $p \cdot B \in \mathcal{B}_N$ and
   $d(p \cdot B, p \cdot E) = d(B, E)$;
4. $d_{\min}(B, E) = d(p \cdot B, E)$ for some $p \in \mathfrak{S}$;
   $d_{\min}(p \cdot B, q \cdot E) = d_{\min}(B, E)$ for $p, q \in \mathfrak{S}$;
   $d_{\min}(B, E) = 0$ exactly when $p \cdot B = E$ for some $p \in \mathfrak{S}$;
   $d_{\min}(B, E) = d_{\min}(E, B)$; and $d_{\min}(B, C) \le d_{\min}(B, E) + d_{\min}(E, C)$.

Source: M. Wochner, J. Brandt, A. von Scholley and I. Ugi, *Chemical similarity, chemical
distance, and its exact determination*, Chimia 42 (1988), 217–225 (§4, p. 221), crediting J.
Dugundji and I. Ugi, *An algebraic model of constitutional chemistry as a basis for chemical
computer programs*, Fortschr. Chem. Forsch. 39 (1973), 19–64, which writes a reaction of an
ensemble with BE-matrix $B$ into one with BE-matrix $E$ as $B + R = E$ with a symmetric reaction
matrix $R$ of entry sum $0$, calls $d(B, E) = \sum_{i,j} |b_{ij} - e_{ij}|$ the chemical distance,
states that it is a genuine distance, the $\ell^1$ distance of the points representing $B$ and
$E$, and minimizes it over the renumberings $PBP^{-1}$ of the atoms. The cited sources do not state
the rest of (1), the evenness in (2), (3) or (4) beyond the definition of $d_{\min}$; they are part
of the target statement to prove here. -/
public theorem_wanted dugundji_ugi_chemical_distance :
    ∀ (n N : ℕ) (Elt : Type) (el : Fin n → Elt),
      let ι : Matrix (Fin n) (Fin n) ℕ → Matrix (Fin n) (Fin n) ℤ := fun B =>
        B.map fun x : ℕ => (x : ℤ)
      (∀ B ∈ beMatrices n N, ∀ E ∈ beMatrices n N, IsReactionMatrix (ι E - ι B)) ∧
      (∀ B ∈ beMatrices n N, ∀ R : Matrix (Fin n) (Fin n) ℤ, IsReactionMatrix R →
        ((∃ C ∈ beMatrices n N, ι C = ι B + R) ↔ ∀ i j, 0 ≤ (B i j : ℤ) + R i j)) ∧
      IsReactionMatrix (0 : Matrix (Fin n) (Fin n) ℤ) ∧
      (∀ R S : Matrix (Fin n) (Fin n) ℤ, IsReactionMatrix R → IsReactionMatrix S →
        IsReactionMatrix (R + S) ∧ IsReactionMatrix (-R)) ∧
      (∀ B ∈ beMatrices n N, ∀ E ∈ beMatrices n N, ∀ C ∈ beMatrices n N,
        (chemDist B E = 0 ↔ B = E) ∧ chemDist B E = chemDist E B ∧
        chemDist B C ≤ chemDist B E + chemDist E C ∧ Even (chemDist B E)) ∧
      (∀ p : Equiv.Perm (Fin n), el ∘ ⇑p = el → ∀ B ∈ beMatrices n N,
        Matrix.reindex p p B ∈ beMatrices n N ∧
        ∀ E ∈ beMatrices n N,
          chemDist (Matrix.reindex p p B) (Matrix.reindex p p E) = chemDist B E) ∧
      (∀ B ∈ beMatrices n N, ∀ E ∈ beMatrices n N, ∀ C ∈ beMatrices n N,
        (∃ p : Equiv.Perm (Fin n), el ∘ ⇑p = el ∧
          minChemDist el B E = chemDist (Matrix.reindex p p B) E) ∧
        (∀ p q : Equiv.Perm (Fin n), el ∘ ⇑p = el → el ∘ ⇑q = el →
          minChemDist el (Matrix.reindex p p B) (Matrix.reindex q q E) = minChemDist el B E) ∧
        (minChemDist el B E = 0 ↔
          ∃ p : Equiv.Perm (Fin n), el ∘ ⇑p = el ∧ Matrix.reindex p p B = E) ∧
        minChemDist el B E = minChemDist el E B ∧
        minChemDist el B C ≤ minChemDist el B E + minChemDist el E C)

end WantedExt.Chemistry.EnumerationTopology
