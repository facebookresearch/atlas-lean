/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Data.Set.Function

/-!
# When a section of a derivation satisfies the weight-zero Rota–Baxter identity

The section followed by the derivation is the identity on the algebra. In the opposite
order, the composite fixes the range of the section.
-/

namespace IntegratedSection

/-- Let $k$ be a commutative ring with identity, $F$ a commutative unital $k$-algebra,
$D : F \to F$ a $k$-derivation, and $P : F \to F$ a $k$-linear map with $D(P(x))=x$
for all $x$. The weight-zero Rota–Baxter identity $P(x)P(y)=P(xP(y)+P(x)y)$ holds for all
$x,y$ if and only if the range of $P$ is closed under multiplication. If the range contains
$1$, then $1=0$ in $F$.

Source: [M. Rosenkranz, G. Regensburger, L. Tec and B. Buchberger, *Symbolic Analysis for
Boundary Problems: From Rewriting to Parametrized Gröbner Bases* (in the linked copy,
the differential algebra and section axioms (2)–(3) on p. 11, Definition 8 and (8) on p. 14,
and Proposition 9 and its proof on p. 15)][rosenkranz2012symbolic] (not read; unverified). -/
public theorem criterion {k F : Type*} [CommRing k] [CommRing F] [Algebra k F]
    (D : Derivation k F F) (P : F →ₗ[k] F) (hs : ∀ x, D (P x) = x) :
    ((∀ x y, P x * P y = P (x * P y + P x * y)) ↔
      ∀ a ∈ P.range, ∀ b ∈ P.range, a * b ∈ P.range) ∧
    (1 ∈ P.range → (1 : F) = 0) := by
  have fix := (show Function.LeftInverse D P from hs).rightInvOn_range
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro h _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, (h x y).symm⟩
  · intro h x y
    have heq := fix (h _ (P.mem_range_self x) _ (P.mem_range_self y))
    rw [D.leibniz, hs, hs, smul_eq_mul, smul_eq_mul, mul_comm (P y), add_comm] at heq
    exact heq.symm
  · intro h
    simpa only [D.map_one_eq_zero, P.map_zero] using (fix h).symm

end IntegratedSection
