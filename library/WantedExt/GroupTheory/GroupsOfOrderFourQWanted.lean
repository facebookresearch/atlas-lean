/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Groups of order $4q$ for a prime $q > 3$

The repository page states that, for a prime $q > 3$, the groups $C_q \times C_4$,
$C_q \times (C_2 \times C_2)$, $C_q \rtimes_{\varphi_1} C_4$ and
$C_q \rtimes_{\varphi_2} (C_2 \times C_2)$, where the generator $1$ of $C_4$ and both $(1, 0)$ and
$(0, 1)$ in $C_2 \times C_2$ act by inversion, are pairwise nonisomorphic and are all the groups of
order $4q$ when $q \equiv 3 \pmod 4$; and that when $q \equiv 1 \pmod 4$ the group
$C_q \rtimes_{\varphi_3} C_4$, where $1 \in C_4$ acts by $x \mapsto x^z$ for an integer $z$ with
$z^2 \equiv -1 \pmod q$, is isomorphic to none of these four, and the five are all the groups of
order $4q$ (`nonempty_mulEquiv_of_card_eq_four_mul`). The repository page notes that Dietrich,
Eick and Pan write the semidirect product with $C_2 \times C_2$ as the one in which one generator of
$C_2 \times C_2$ acts by inversion and the other acts trivially; the theorem's docstring gives the
details.

That the actions exist, the orders of these groups, and which of them are abelian are proved in
`MathlibExt.GroupTheory.SpecificGroups.GroupsOfOrderFourQ`.
-/

public section

universe u

namespace MathlibExt.GroupTheory.GroupsOfOrderFourQWanted

/-- **Groups of order $4q$ for a prime $q > 3$.** Let $q > 3$ be a prime, and write $C_q$, $C_4$
and $C_2 \times C_2$ for the groups $\mathbb{Z}/q\mathbb{Z}$, $\mathbb{Z}/4\mathbb{Z}$ and
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, written multiplicatively. Let
$\varphi_1 : C_4 \to \operatorname{Aut}(C_q)$ be a homomorphism under which the generator $1$ of
$C_4$ acts by inversion $x \mapsto x^{-1}$, and let
$\varphi_2 : C_2 \times C_2 \to \operatorname{Aut}(C_q)$ be a homomorphism under which $(1, 0)$
and $(0, 1)$ both act by inversion. The repository page states the following.

- The groups $C_q \times C_4$, $C_q \times (C_2 \times C_2)$, $C_q \rtimes_{\varphi_1} C_4$ and
  $C_q \rtimes_{\varphi_2} (C_2 \times C_2)$ are pairwise nonisomorphic.
- If $q \equiv 3 \pmod 4$, then every group of order $4q$ is isomorphic to one of these four
  groups.
- If $q \equiv 1 \pmod 4$, then for every integer $z$ with $z^2 \equiv -1 \pmod q$ and every
  homomorphism $\varphi_3 : C_4 \to \operatorname{Aut}(C_q)$ under which $1$ acts by
  $x \mapsto x^z$, the group $C_q \rtimes_{\varphi_3} C_4$ is isomorphic to none of these four
  groups, and every group of order $4q$ is isomorphic to one of the five groups.

A group of order $4q$ is a group with exactly $4q$ elements.

[H. Dietrich, B. Eick and X. Pan (in the authors’ corrected arXiv copy, §2.1, Theorem 2.1(a),
p. 2; §2.2, Theorem 2.2, Notation 2.3 and Table 1, p. 3; §3.4, p. 10 (specialize $p=2$, $q>3$))
(not read; unverified)][dietrich2022groups] give this classification with
$C_q \rtimes_{\varphi_2} (C_2 \times C_2)$ replaced by the semidirect product in which one generator
of $C_2 \times C_2$ acts by inversion and the other acts trivially. The repository page credits
[J. S. Milne (Lemma 3.18, p. 49 (changing coordinates in the acting group))
(not read; unverified)][milneGroupTheoryV401] for the change of coordinates in $C_2 \times C_2$
that turns that group into $C_q \rtimes_{\varphi_2} (C_2 \times C_2)$, and gives no full reference
for K. Conrad's *Semidirect products*.

Source: as stated on the repository page
[Groups of order 4q for an odd prime q > 3](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/GroupTheory/extensions-and-cohomology/semidirect-products-and-split-extensions/groups-of-small-order/groups-of-order-4q.md),
which credits [H. Dietrich, B. Eick and X. Pan, *Groups whose orders factorise into at most four
primes* (in the authors’ corrected arXiv copy, §2.1, Theorem 2.1(a), p. 2; §2.2, Theorem 2.2,
Notation 2.3 and Table 1, p. 3; §3.4, p. 10 (specialize $p=2$, $q>3$))][dietrich2022groups]
(not read; unverified), K. Conrad, *Semidirect products* (Theorem 7.1, p. 12, and proof,
pp. 13–14, (7.2)–(7.4) and concluding paragraph) (not read; unverified), and [J. S. Milne,
*Group Theory* (Lemma 3.18, p. 49 (changing coordinates in the acting
group))][milneGroupTheoryV401] (not read; unverified) -/
public theorem_wanted nonempty_mulEquiv_of_card_eq_four_mul {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (φ₁ : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod q)))
    (hφ₁ : ∀ x, φ₁ (Multiplicative.ofAdd 1) x = x⁻¹)
    (φ₂ : Multiplicative (ZMod 2 × ZMod 2) →* MulAut (Multiplicative (ZMod q)))
    (hφ₂ : ∀ x, φ₂ (Multiplicative.ofAdd (1, 0)) x = x⁻¹ ∧
      φ₂ (Multiplicative.ofAdd (0, 1)) x = x⁻¹) :
    (IsEmpty (Multiplicative (ZMod q) × Multiplicative (ZMod 4) ≃*
        Multiplicative (ZMod q) × Multiplicative (ZMod 2 × ZMod 2)) ∧
      IsEmpty (Multiplicative (ZMod q) × Multiplicative (ZMod 4) ≃*
        Multiplicative (ZMod q) ⋊[φ₁] Multiplicative (ZMod 4)) ∧
      IsEmpty (Multiplicative (ZMod q) × Multiplicative (ZMod 4) ≃*
        Multiplicative (ZMod q) ⋊[φ₂] Multiplicative (ZMod 2 × ZMod 2)) ∧
      IsEmpty (Multiplicative (ZMod q) × Multiplicative (ZMod 2 × ZMod 2) ≃*
        Multiplicative (ZMod q) ⋊[φ₁] Multiplicative (ZMod 4)) ∧
      IsEmpty (Multiplicative (ZMod q) × Multiplicative (ZMod 2 × ZMod 2) ≃*
        Multiplicative (ZMod q) ⋊[φ₂] Multiplicative (ZMod 2 × ZMod 2)) ∧
      IsEmpty (Multiplicative (ZMod q) ⋊[φ₁] Multiplicative (ZMod 4) ≃*
        Multiplicative (ZMod q) ⋊[φ₂] Multiplicative (ZMod 2 × ZMod 2))) ∧
    (q % 4 = 3 → ∀ (G : Type u) [Group G], Nat.card G = 4 * q →
      Nonempty (G ≃* Multiplicative (ZMod q) × Multiplicative (ZMod 4)) ∨
        Nonempty (G ≃* Multiplicative (ZMod q) × Multiplicative (ZMod 2 × ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod q) ⋊[φ₁] Multiplicative (ZMod 4)) ∨
        Nonempty (G ≃* Multiplicative (ZMod q) ⋊[φ₂] Multiplicative (ZMod 2 × ZMod 2))) ∧
    (q % 4 = 1 → ∀ z : ℤ, z ^ 2 ≡ -1 [ZMOD q] →
      ∀ φ₃ : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod q)),
        (∀ x, φ₃ (Multiplicative.ofAdd 1) x = x ^ z) →
          (IsEmpty (Multiplicative (ZMod q) ⋊[φ₃] Multiplicative (ZMod 4) ≃*
              Multiplicative (ZMod q) × Multiplicative (ZMod 4)) ∧
            IsEmpty (Multiplicative (ZMod q) ⋊[φ₃] Multiplicative (ZMod 4) ≃*
              Multiplicative (ZMod q) × Multiplicative (ZMod 2 × ZMod 2)) ∧
            IsEmpty (Multiplicative (ZMod q) ⋊[φ₃] Multiplicative (ZMod 4) ≃*
              Multiplicative (ZMod q) ⋊[φ₁] Multiplicative (ZMod 4)) ∧
            IsEmpty (Multiplicative (ZMod q) ⋊[φ₃] Multiplicative (ZMod 4) ≃*
              Multiplicative (ZMod q) ⋊[φ₂] Multiplicative (ZMod 2 × ZMod 2))) ∧
          ∀ (G : Type u) [Group G], Nat.card G = 4 * q →
            Nonempty (G ≃* Multiplicative (ZMod q) × Multiplicative (ZMod 4)) ∨
              Nonempty (G ≃* Multiplicative (ZMod q) × Multiplicative (ZMod 2 × ZMod 2)) ∨
              Nonempty (G ≃* Multiplicative (ZMod q) ⋊[φ₁] Multiplicative (ZMod 4)) ∨
              Nonempty (G ≃* Multiplicative (ZMod q) ⋊[φ₂] Multiplicative (ZMod 2 × ZMod 2)) ∨
              Nonempty (G ≃* Multiplicative (ZMod q) ⋊[φ₃] Multiplicative (ZMod 4)))

end MathlibExt.GroupTheory.GroupsOfOrderFourQWanted
