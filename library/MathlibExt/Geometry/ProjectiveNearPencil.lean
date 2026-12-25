/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Constructions
import Mathlib.Combinatorics.Configuration

/-!
# Near-pencils of projective lines

In the projective plane `ℙ K (Fin 3 → K)` over a field `K`, a line is recorded by its coordinate
vector, again a point of `ℙ K (Fin 3 → K)`, and the point `p` lies on the line `ℓ` when
`Projectivization.orthogonal p ℓ`: the dot product of representatives vanishes. A finite set of
lines is concurrent when one point lies on all of them. A set of `n` lines is a near-pencil when
exactly `n - 1` of its lines are concurrent: some `n - 1` of them are concurrent, and not all `n`
are. Kelly and Moser use the notion in the real projective plane, `K = ℝ`.

## Main definitions

* `MathlibExt.Geometry.ProjectiveNearPencil.IsConcurrent`: a set of lines with a common point.
* `MathlibExt.Geometry.ProjectiveNearPencil.IsNearPencil`: a set of `n` lines exactly `n - 1` of
  which are concurrent.

## Main results

* `MathlibExt.Geometry.ProjectiveNearPencil.isNearPencil_iff`: a set of `n ≥ 3` lines is a
  near-pencil if and only if some point lies on exactly `n - 1` of its lines.

## References

* L. M. Kelly and W. O. J. Moser, *On the number of ordinary lines determined by `n` points*,
  Canad. J. Math. 10 (1958), 210–219, §2, p. 211 (not read; unverified),
  https://doi.org/10.4153/CJM-1958-024-6.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace MathlibExt.Geometry.ProjectiveNearPencil

variable {K : Type*} [Field K]

/-- **Concurrent lines.** A set $T$ of lines of the projective plane $\mathbb{P}(K^3)$ over a
field $K$, each recorded by its coordinate vector, is concurrent when some point $p$ lies on every
line of $T$: the dot product of representatives of $p$ and of each line vanishes. -/
def IsConcurrent (T : Finset (ℙ K (Fin 3 → K))) : Prop :=
  ∃ p : ℙ K (Fin 3 → K), ∀ ℓ ∈ T, p.orthogonal ℓ

/-- **Near-pencil.** A set $S$ of $n$ lines of the projective plane $\mathbb{P}(K^3)$ over a field
$K$, each recorded by its coordinate vector, is a near-pencil when exactly $n - 1$ of its lines are
concurrent: some $n - 1$ of its lines pass through a common point, and its $n$ lines do not.

Source: L. M. Kelly and W. O. J. Moser, *On the number of ordinary lines determined by $n$
points*, Canad. J. Math. 10 (1958), 210–219, §2, p. 211 (not read; unverified),
https://doi.org/10.4153/CJM-1958-024-6, in the real projective plane, $K = \mathbb{R}$. -/
def IsNearPencil (S : Finset (ℙ K (Fin 3 → K))) : Prop :=
  (∃ T ⊆ S, T.card + 1 = S.card ∧ IsConcurrent T) ∧ ¬ IsConcurrent S

open Classical in
/-- **Near-pencils by the lines through one point.** A set $S$ of $n \ge 3$ lines of the projective
plane over a field is a near-pencil if and only if some point lies on exactly $n - 1$ lines of $S$.

Derived here from the definition: two distinct points lie on at most one common line. -/
theorem isNearPencil_iff {S : Finset (ℙ K (Fin 3 → K))} (hS : 3 ≤ S.card) :
    IsNearPencil S ↔
      ∃ p : ℙ K (Fin 3 → K), (S.filter fun ℓ => p.orthogonal ℓ).card + 1 = S.card := by
  constructor
  · rintro ⟨⟨T, hTS, hcard, p, hp⟩, hnot⟩
    refine ⟨p, ?_⟩
    have hT : T ⊆ S.filter fun ℓ => p.orthogonal ℓ :=
      fun ℓ hℓ => Finset.mem_filter.2 ⟨hTS hℓ, hp ℓ hℓ⟩
    have hle := Finset.card_le_card hT
    have hlt : (S.filter fun ℓ => p.orthogonal ℓ).card < S.card := by
      refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => hnot ⟨p, fun ℓ hℓ => ?_⟩⟩
      exact (Finset.mem_filter.1 (hsub hℓ)).2
    omega
  · rintro ⟨p, hp⟩
    refine ⟨⟨S.filter fun ℓ => p.orthogonal ℓ, Finset.filter_subset _ _, hp,
      p, fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2⟩, ?_⟩
    rintro ⟨q, hq⟩
    have h2 : 1 < (S.filter fun ℓ => p.orthogonal ℓ).card := by omega
    obtain ⟨ℓ₁, h₁, ℓ₂, h₂, hne⟩ := Finset.one_lt_card.1 h2
    rw [Finset.mem_filter] at h₁ h₂
    have hpq : p = q := (Configuration.ofField.eq_or_eq_of_orthogonal h₁.2 (hq ℓ₁ h₁.1) h₂.2
      (hq ℓ₂ h₂.1)).resolve_right hne
    subst hpq
    rw [Finset.filter_true_of_mem hq] at hp
    omega

end MathlibExt.Geometry.ProjectiveNearPencil
