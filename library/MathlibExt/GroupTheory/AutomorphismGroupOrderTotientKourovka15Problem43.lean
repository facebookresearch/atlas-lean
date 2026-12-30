/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AutomorphismGroupOrderTotient
import MathlibExt.GroupTheory.SignPath.Count
import Mathlib.Tactic.Ring

/-!
# A noncyclic group attaining the totient

The group in `SignPath` has order `2 ^ 5 * 3 ^ 14`. Its automorphisms are all inner,
and the kernel of conjugation has order three. The quotient therefore has precisely
the order prescribed by Euler's function.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 15.43 (M.
Deaconescu). UnsolvedMath record UM-00701131 (`KOU-15.43`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.AutomorphismGroupOrderTotientKourovka15Problem43Wanted

private lemma totient_order (n : ℕ) : (2 ^ 5 * 3 ^ (n + 1)).totient = 2 ^ 5 * 3 ^ n := by
  rw [Nat.totient_mul (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _),
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 2) 4,
    Nat.totient_prime_pow_succ (by decide : Nat.Prime 3) n]
  ring

/--
**Deaconescu's cyclicity conjecture fails (Kourovka 15.43(b)).** Not every finite group $G$ with
$|\mathrm{Aut}(G)| = \varphi(|G|)$ is cyclic: there is a non-cyclic finite group $G$ with
$|\mathrm{Aut}(G)| = \varphi(|G|)$, where $\varphi$ is Euler's totient function and
$\mathrm{Aut}(G)$ is the group of automorphisms of $G$.

Bray and Wilson prove more than is stated here: there are infinitely many such non-cyclic groups.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 15.43 (M.
Deaconescu); resolution: J. N. Bray and R. A. Wilson, On the orders of automorphism groups of finite
groups, Bull. London Math. Soc. 37 (2005), no. 3, 381-385, main results (groups with |Aut G| <
φ(|G|), infinitely many non-cyclic groups with |Aut G| = φ(|G|), and |Aut G|/φ(|G|) arbitrarily
small); Kourovka Archive, Problem 15.43 (both answers negative),
https://webspace.maths.qmul.ac.uk/j.n.bray/web/Publ/AutG/.
-/
public theorem autOrderEqTotientImpliesCyclic_refuted : ¬ autOrderEqTotientImpliesCyclic := by
  intro h
  apply SignPath.not_cyclic
  apply h SignPath.G
  exact SignPath.card_aut.trans ((totient_order 13).symm.trans
    (congrArg Nat.totient SignPath.card_group.symm))

end MathlibExt.GroupTheory.AutomorphismGroupOrderTotientKourovka15Problem43Wanted
