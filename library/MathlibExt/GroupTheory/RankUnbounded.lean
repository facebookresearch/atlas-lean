/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FullPrimeMaximalSupersolubleKourovka19Problem55
public import MathlibExt.GroupTheory.SigmaSubnormal

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Unbounded chief-factor rank under Monakhov's condition

The rank assertion of Kourovka Notebook Problem 19.55(b), UnsolvedMath record UM-00701603
(`KOU-19.55`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The rank and Fitting-height proofs use two common definitions. `algebraAction` is the action
of a group on the additive group of a module over its group algebra. `FullPrimeForcesTop` says
that no proper subgroup has the full prime spectrum.
-/

open MathlibExt.GroupTheory.KourovkaNotebookShared
open SemidirectProduct
open scoped MonoidAlgebra

namespace MathlibExt.GroupTheory.FullPrimeMaximalSupersolubleKourovka19Problem55Wanted

@[expose] public section

/-- **Chief factor of rank above a bound.** A group $G$ has a chief factor of rank greater than a
natural number $r$ when there are a chief factor $A / B$ of $G$, a prime $p$ and a natural number
$k > r$ such that the index $[A : B]$ equals $p^k$.

A chief factor of a finite soluble group is an elementary abelian $p$-group, of rank $k$ when its
order is $p^k$. -/
def HasChiefFactorRankGT (G : Type*) [Group G] (r : ℕ) : Prop :=
  ∃ A B : Subgroup G, IsChiefFactor A B ∧ ∃ p k : ℕ, p.Prime ∧ B.relIndex A = p ^ k ∧ r < k

/-- **Unbounded chief-factor rank under Monakhov's condition (the claim).** The statement that for
every natural number $r$ there is a finite soluble group $G$ satisfying Monakhov's condition
(every maximal subgroup $M$ of $G$ with $\pi(M) = \pi(G)$ is supersoluble, where $\pi(X)$ is the
set of prime divisors of $|X|$) that has a chief factor $A/B$ of order $p^k$ for some prime $p$
and some $k > r$. This is the answer to Kourovka 19.55(b) for the rank. -/
def rankUnbounded : Prop :=
  ∀ r : ℕ, ∃ (G : Type) (_ : Group G) (_ : Finite G), Group.IsSolvable G ∧
    MaximalFullPrimeSupersoluble G ∧ HasChiefFactorRankGT G r

end

-- The faithful action embeds the acting group into the set of all self-maps of the kernel.
private lemma large_chief_factor {G V : Type} [Group G] [AddCommGroup V] [Finite V]
    [Module (ZMod 2)[G] V] [IsSimpleModule (ZMod 2)[G] V] {r : ℕ}
    (hfaith : Function.Injective (algebraAction 2 G V))
    (hsize : (2 ^ r) ^ (2 ^ r) < Nat.card G) :
    HasChiefFactorRankGT (Multiplicative V ⋊[algebraAction 2 G V] G) r := by
  let : Module (ZMod 2) V := Module.compHom V (algebraMap (ZMod 2) (ZMod 2)[G])
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let k := Module.finrank (ZMod 2) V
  have hcard : Nat.card (Multiplicative V) = 2 ^ k := by
    rw [Nat.card_congr Multiplicative.toAdd, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod]
  have hk : r < k := by
    by_contra! hle
    have hpow : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hle
    apply hsize.not_ge
    calc
      Nat.card G ≤ Nat.card (Multiplicative V → Multiplicative V) :=
        Nat.card_le_card_of_injective _ (DFunLike.coe_injective.comp hfaith)
      _ = (2 ^ k) ^ (2 ^ k) := by rw [Nat.card_fun, hcard]
      _ ≤ (2 ^ r) ^ (2 ^ r) := (Nat.pow_le_pow_left hpow _).trans
        (Nat.pow_le_pow_right (by positivity) hpow)
  let E := Multiplicative V ⋊[algebraAction 2 G V] G
  let K := (rightHom : E →* G).ker
  have hK : Nat.card K = 2 ^ k := by
    rw [show K = (inl : Multiplicative V →* E).range from range_inl_eq_ker_rightHom.symm,
      ← Nat.card_congr (MonoidHom.ofInjective inl_injective).toEquiv, hcard]
  have hne : K ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at hK
    exact (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : k ≠ 0)).ne hK
  refine ⟨K, ⊥, ⟨inferInstance, inferInstance, bot_lt_iff_ne_bot.mpr hne, ?_⟩,
    2, k, Nat.prime_two, K.relIndex_bot_left.trans hK, hk⟩
  intro N hN _ hNK
  exact or_iff_not_imp_left.mpr fun hn ↦ le_antisymm hNK (ker_le_of_normal hfaith hn)

/--
**Unbounded chief-factor rank under Monakhov's condition.** For every natural number $r$ there is
a finite soluble group $G$ such that every maximal subgroup $M$ of $G$ with $\pi(M) = \pi(G)$ is
supersoluble, where $\pi(X)$ is the set of prime divisors of $|X|$, and $G$ has a chief factor
$A/B$ (normal subgroups $B < A$ of $G$ with no normal subgroup of $G$ strictly between them) of
order $p^k$ for some prime $p$ and some $k > r$.

Moretó's groups $G_n = V_1 \cdots V_n$ (Theorem B and its proof) are such examples: their minimal
normal subgroup $V_n$, an elementary abelian chief factor, has rank tending to infinity; the
Kourovka Archive records "there is not any bound for ... the rank".

Source: E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue, arXiv:1401.0300v49
(2026), Archive of Solved Problems, Problem 19.55 (V. S. Monakhov); resolution: A. Moretó, Finite
groups whose maximal subgroups of order divisible by all the primes are supersolvable, Monatsh.
Math. 195 (2021), no. 3, 497-500 (arXiv:2010.04808), Theorem A (every nonabelian simple group occurs
as a composition factor), Theorem B (solvable examples of arbitrarily large nilpotency length and
rank) and Theorem C (the p-length is 1 for every prime divisor p of |G|); Kourovka Archive, Problem
19.55, https://arxiv.org/abs/2010.04808.
-/
public theorem rankUnbounded_holds : rankUnbounded := by
  intro r
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes ((2 ^ r) ^ (2 ^ r) + 3)
  let : Fact q.Prime := ⟨hprime⟩
  let G := Multiplicative (ZMod q)
  have hc : Nat.card G = q := Nat.card_zmod _
  have hp : ¬ 2 ∣ Nat.card G := by
    rw [hc, Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime]
    omega
  have hfull : FullPrimeForcesTop G := by
    intro H hH
    apply H.eq_top_of_le_card
    rw [hc] at hH ⊢
    apply Nat.le_of_dvd Nat.card_pos
    apply Nat.dvd_of_mem_primeFactors
    rw [hH, hprime.primeFactors]
    exact Finset.mem_singleton_self _
  have : Fact (Nat.card G).Prime := ⟨hc.symm ▸ hprime⟩
  obtain ⟨a, ha⟩ := exists_ne (1 : G)
  obtain ⟨V, hV, hfaith⟩ := exists_faithful_simple hp a ha fun N _ hn ↦ by
    rw [N.eq_bot_or_eq_top_of_prime_card.resolve_left hn]
    exact Subgroup.mem_top _
  have : Finite (ZMod 2)[G] :=
    Finite.of_equiv _ (MonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite).symm
  let E := Multiplicative V ⋊[algebraAction 2 G V] G
  have : Finite E := Finite.of_equiv _ equivProd.symm
  refine ⟨E, inferInstance, inferInstance, extension_solvable, ?_,
    large_chief_factor hfaith (by omega)⟩
  intro M hM hπ
  exact (hM.ne_top (extension_fullPrimeForcesTop hp hfull M hπ)).elim

end MathlibExt.GroupTheory.FullPrimeMaximalSupersolubleKourovka19Problem55Wanted
