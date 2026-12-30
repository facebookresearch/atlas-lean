/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Oka
import MathlibExt.RingTheory.Ideal.MembershipOperations

/-! # Strong Oka families and the test with principal ideals -/

namespace StrongFamilies

variable {R : Type*} [CommRing R]

/-- **Strong Oka condition.** A family $F$ of ideals of a commutative ring $R$ with identity
is strongly Oka if it contains $R$ and, for all ideals $I,J$, membership of both $I+J$ and
$(I:J)=\{x\in R : xJ\subseteq I\}$ in $F$ implies membership of $I$ in $F$. Unlike the
principal ideal test in `Ideal.IsOka`, this allows arbitrary $J$. The zero ring is allowed.

Source: T. Y. Lam and M. L. Reyes,
[*A Prime Ideal Principle in Commutative Algebra*](https://www.math.uci.edu/~mreyes/oka1.pdf),
*Journal of Algebra* 319 (2008), 3006–3027, §2, Definition 2.1 (strong Oka alternative),
author PDF p. 3, and the two-ideal colon notation at the end of §1 on the same page
(not read; unverified). -/
@[expose] public def strong (F : Set (Ideal R)) : Prop :=
  ⊤ ∈ F ∧ ∀ I J : Ideal R, I + J ∈ F → I.colon (J : Set R) ∈ F → I ∈ F

/-- In a commutative ring with identity, $I+J$ consists of sums $a+b$ with $a\in I$ and
$b\in J$, and $(I:J)$ consists of the $x$ with $xy\in I$ for every $y\in J$. Using any
ideals specified by these membership tests gives an equivalent strong Oka condition on $F$.
Every strongly Oka family satisfies `Ideal.IsOka`. The sum criterion is the first part of
`Ideal.mem_add_inf_mul_iff`.

Source: [The Mathlib Community, *Mathlib* (Submodule.mem_colon, Ideal.add_eq_sup and
Ideal.IsOka)][mathlib-v4-36-0] (not read; unverified). -/
public theorem rules (F : Set (Ideal R)) :
    (∀ (I J : Ideal R) (x : R), (x ∈ I + J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x) ∧
      (x ∈ I.colon (J : Set R) ↔ ∀ y ∈ J, x * y ∈ I)) ∧
    (strong F ↔ ⊤ ∈ F ∧ ∀ (I J S C : Ideal R),
      (∀ x, x ∈ S ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x) →
      (∀ x, x ∈ C ↔ ∀ y ∈ J, x * y ∈ I) → S ∈ F → C ∈ F → I ∈ F) ∧
    (strong F → Ideal.IsOka (fun I ↦ I ∈ F)) := by
  have ops (I J : Ideal R) (x : R) : (x ∈ I + J ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = x) ∧
      (x ∈ I.colon (J : Set R) ↔ ∀ y ∈ J, x * y ∈ I) :=
    ⟨(Ideal.mem_add_inf_mul_iff I J x).1, Submodule.mem_colon⟩
  refine ⟨ops, ⟨?_, ?_⟩, ?_⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro I J S C hs hc
    have hS : S = I + J := SetLike.ext fun x ↦ (hs x).trans (ops I J x).1.symm
    have hC : C = I.colon (J : Set R) := SetLike.ext fun x ↦ (hc x).trans (ops I J x).2.symm
    rw [hS, hC]
    exact h.2 I J
  · rintro ⟨ht, h⟩
    exact ⟨ht, fun I J ↦ h I J _ _ (fun x ↦ (ops I J x).1) (fun x ↦ (ops I J x).2)⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro I a hs hc
    exact h.2 I (Ideal.span {a}) (by rwa [Ideal.add_eq_sup]) hc

end StrongFamilies
