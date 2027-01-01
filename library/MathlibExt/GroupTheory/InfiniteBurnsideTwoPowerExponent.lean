/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.Tower

/-!
# Infinite finitely generated groups of exponent a power of two

The existence theorem formalized here was first proved by S. V. Ivanov, *The free Burnside groups
of sufficiently large exponents*, Int. J. Algebra Comput. 4 (1994), 1–308. See also I. G. Lysenok,
*Infinite Burnside groups of even exponent*, Izv. Math. 60 (1996), 453–654.
This formalisation makes no claim of independence or priority.

The proof builds a tower of quotients of the free group on two generators, choosing `2 ^ 233` as
the power in the identity imposed in the limit.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.1 (S. I.
Adian). UnsolvedMath record UM-00700212 (`KOU-4.1`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Background on small cancellation: T. Delzant and M. Gromov, *Courbure mésoscopique et théorie de
la toute petite simplification*, J. Topol. 1 (2008), 804–836; F. Dahmani, V. Guirardel and
D. Osin, *Hyperbolically embedded subgroups and rotating families in groups acting on hyperbolic
spaces*, arXiv:1111.7048, §5.1; R. Coulon, *Small cancellation theory and Burnside problem*,
Int. J. Algebra Comput. 24 (2014), arXiv:1302.6933, §6.

Related work: R. Coulon, *Infinite periodic groups of even exponents*, arXiv:1810.08372.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponentKourovka4Problem1Wanted

/-- Kourovka 4.1 (S. I. Adian): there is an infinite finitely generated group satisfying an
identity `x^(2^n) = 1` for some `n`. -/
def existsInfiniteFGGroupTwoPowerExponent : Prop :=
  ∃ (n : ℕ) (G : Type) (_ : Group G), Group.FG G ∧ Infinite G ∧ ∀ g : G, g ^ (2 ^ n) = 1

/--
Resolved true: Ivanov and Lysenok proved that the free Burnside groups `B(m, 2^k)`, `m ≥ 2`, are
infinite for large `k`; the Kourovka Archive answers 4.1 "It has been found". Source: E. I. Khukhro
and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.1 (S. I. Adian); resolution: S. V.
Ivanov, The free Burnside groups of sufficiently large exponents, Int. J. Algebra Comput. 4 (1994),
no. 1-2, 1-308; I. G. Lysenok, Infinite Burnside groups of even exponent, Izv. Math. 60 (1996), no.
3, 453-654, Ivanov, abstract: construction of the free Burnside groups `B(m, n)`, `m > 1`, `n ≥
2^48` odd or divisible by `2^9`, solving the Burnside problem in the negative for these exponents
(so `B(2, 2^k)` is infinite for `k ≥ 48`); Lysenok, abstract: a negative solution to the Burnside
problem for exponents `n = 16k ≥ 8000`; Kourovka Archive of Solved Problems, Problem 4.1: It has
been found, https://doi.org/10.1142/S0218196794000026.
-/
public theorem existsInfiniteFGGroupTwoPowerExponent_holds :
    existsInfiniteFGGroupTwoPowerExponent :=
  InfiniteBurnsideTwoPowerExponent.exists_infinite_fg_two_power_exponent_of_tower
    InfiniteBurnsideTwoPowerExponent.evenTower

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponentKourovka4Problem1Wanted
