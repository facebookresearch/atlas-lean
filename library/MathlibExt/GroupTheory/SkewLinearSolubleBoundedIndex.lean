/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite linear groups over skew fields of characteristic zero (Kourovka Notebook Problem 3.14)

Kourovka Notebook, Problem 3.14 (A. E. Zalesskiĭ): let `G` be a finite group of `n × n` matrices
over a skew field `T` of characteristic zero. Prove that `G` has a soluble normal subgroup `H` whose
index in `G` is not greater than some number `f(n)` not depending on `G` or `T`.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Solvable
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.SchurBound
import MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal.SemisimpleImages

/-!
# Finite groups of matrices over division rings of characteristic zero

There is a function `f` on the natural numbers such that every finite group of invertible `n × n`
matrices over a division ring of characteristic zero has a soluble normal subgroup of index at most
`f n` (`finiteSkewLinearGroupSolubleBoundedIndex_holds`).

The first proof is due to B. Hartley and M. A. Shahabi Shojaei, Math. Proc. Cambridge Phil. Soc. 92
(1982), 55–64. This formalisation makes no claim of independence or priority.

## Map of the proof

Files are named without their folder `SkewLinearSolubleBoundedIndex/Internal`. For a division ring
`D`, `M_k(D)` is the ring of `k × k` matrices over `D` and `GL_k(D)` its group of units. A
finite-dimensional division algebra `D` with centre `K` has `[D : K] = m ^ 2`, and `m` is its index.
"Simple" means simple and not soluble, and "bounded by `n`" means at most a number that depends on
`n` only. `T` is a division ring of characteristic zero, and `X` a finite subgroup of `GL_n(T)`.

**1. Reduction to semisimple images (`SemisimpleImages`).** Call a group `W` semisimple if the
kernels of its surjections onto simple groups meet trivially. If the semisimple images of the
subgroups of a finite group `Y` have order at most `b`, then `Y` has a soluble normal subgroup of
index bounded by `b` (`exists_solvable_normal_index_le`). To see this, divide `Y` by its largest
soluble normal subgroup. If the quotient is not trivial, a minimal normal subgroup `N` of it is
semisimple, so `|N| ≤ b` and the centralizer of `N` has index at most `b!`. If `W` is a semisimple
image of a subgroup of this centralizer, then `W × N` is one of a subgroup of the quotient, so
`|W| < b`, and induction on `b` bounds the order of the centralizer. So the theorem follows once
every semisimple image of `X` has order bounded by `n`, which is `exists_bound_semisimple_section`
in `SchurBound`.

**2. Reduction to simple images (`LinearPGroups`, `SchurBound`).** A quotient of `X` of exponent
dividing `m > 0` has order bounded by `n` and `m` (`exists_bound_quotient_exponent`). If all simple
images of `X` have order at most `b`, a semisimple image has exponent dividing `b!`. So it is enough
to bound the simple images `S` of `X`, which is `exists_bound_simple_section`.

**3. Reduction to perfect central covers (`LinearPGroups`).** Let `X` map onto the simple group `S`,
and let `U` be a subgroup of `X` that is minimal among those that map onto `S` (`minimal_lift`).
Then `U` is perfect, the kernel of `U → S` is soluble, and `|S| ≤ r!` for the index `r` of every
proper subgroup of `U` (`minimal_lift_properties`). There is `c`, depending on `n` only, such that
the soluble normal subgroups of a perfect finite subgroup of `GL_n(T)` are central if it has no
proper subgroup of index at most `c` (`central_solvable_normal`). So `|S| ≤ c!`, or the kernel of
`U → S` is central. From here on `X` is perfect and maps onto `S` with central kernel.

**4. A complex representation of bounded degree (`SchurBound`).** The rational algebra spanned by
`X` in `M_n(T)` is a product of algebras `M_k(D)` with `1 ≤ k ≤ n`, where `D` is a
finite-dimensional division algebra over the rational numbers, and `X` has a nontrivial image in one
of them. The dimension of `D` over its centre `K` is bounded by `k` (`exists_schur_bound`; steps 5
to 8 prove this). As `K` embeds in `ℂ`, left multiplication on `M_k(D)` gives `X` a nontrivial
complex representation of degree bounded by `n`. By Jordan's theorem (`jordan_linear_groups`) its
image has an abelian normal subgroup of bounded index. This subgroup is not the whole image, because
`X` is perfect, so its preimage in `X` does not map onto `S`, and the order of `S` is at most the
index (`exists_bound_quasisimple`).

**5. The index of `D`, one prime power at a time (`SplitElements`, `IndexBound`).** Let `Y` be the
image of `X` in `GL_k(D)`. It spans `M_k(D)` over `K`, so the index `m` of `D` divides `|Y|`, and if
`Y` is trivial then `m = 1` and the bound is immediate. Otherwise `Y` is perfect and maps onto `S`
with central kernel; since `Y` spans `M_k(D)`, the kernel consists of scalars and embeds in the
multiplicative group of `K` (`scalar_center` in `SchurBound`). Let `p` be a prime and `p ^ j ∣ m`.

* There is `J`, depending on `k` only, such that an element of `K` whose order divides `|Y|` has
  order at most `J` (`bound_split_divisor`; it needs that `Y` is a perfect finite subgroup of
  `GL_k(D)` that maps onto `S` with central kernel, that `D` is a finite-dimensional division
  algebra over a field `K` of characteristic zero that embeds in `ℂ`, and that the kernel of `Y → S`
  embeds in the multiplicative group of `K`). In particular the orders `p ^ b` of elements of `K`
  with `b ≤ j` are at most `J`.
* If the orders `p ^ b` of elements of `K` with `b ≤ j` are at most `J`, then `p ^ j` is bounded by
  `k` and `J` (`index_bound`; it needs that `D` is a finite-dimensional division algebra whose
  centre `K` has characteristic zero, and that the image of a finite group in `GL_k(D)` spans
  `M_k(D)` over `K`).

So all prime powers that divide `m` are at most a number `C` that depends on `k` only, hence
`m ≤ C!` and `[D : K] ≤ (C!) ^ 2`.

**6. Localisation at `p` (`Hyperelementary`, `SpanComponents`, `PrimitiveConfiguration`).** Let a
finite group `G` be mapped to `GL_k(D)` as in `index_bound`. Some subgroup `H` of `G` has a normal
cyclic subgroup `C` of order prime to `p` such that every element of `H` has a power with exponent a
power of `p` in `C`, and the matrices that commute with the image of `H` form an algebra of
dimension prime to `p` over `K` (`exists_p_hyper_centralizer`, for the image of `G` in any
finite-dimensional algebra with centre `K` that it spans). The algebra spanned by the image of `H`
has a simple component `M_l(E)` in which `p ^ j` still divides the index of `E`
(`component_transfer` in case (a), part of `exists_twisted_corner` in case (b)). From the spanning
image of `H` there, `exists_primitive_configuration` obtains, for some `1 ≤ n ≤ l`, a finite
subgroup of `GL_n(E)` spanning `M_n(E)` over the centre of `E`, with a normal subgroup `A` that
contains its centralizer and spans a field over that centre, and with a `p`-group as quotient by
`A`. There are two cases.

* (a) `p = 2`, or `K` has an element of order `p`. The component is `M_l(E)`, `1 ≤ l ≤ k`, for a
  division algebra `E` of index `i` with `p ^ j ∣ i`, whose centre `Z` has degree prime to `p` over
  `K`. So the orders of elements of `Z` that are powers of `p` occur in `K` (`roots_descent` in
  `IndexBound`), and step 7 bounds `p ^ j`.
* (b) `p` is odd and `K` has no element of order `p`. Then there are a finite subgroup `U` of
  `GL_r(D)`, `1 ≤ r ≤ k`, a normal subgroup `A` of `U` that contains its centralizer, with `U ⧸ A` a
  `p`-group, and a finite Galois extension `L` of `K` in `M_r(D)` whose automorphisms over `K`
  commute, that contains `A`, that `U` normalizes, and whose centralizer has dimension prime to `p`
  over `L`. Here `p ^ j ≤ |U ⧸ A|` (`exists_twisted_corner`), and step 8 bounds this order.

**7. Case (a): norms from Jacobi sums (`PrimitiveBound` and the files it uses).** Let `E` be a
finite-dimensional division algebra with centre `Z`, of characteristic zero, and index `i`, and `G`
a finite subgroup of `GL_n(E)`, `1 ≤ n ≤ k`, that spans `M_n(E)` over `Z`, with a normal subgroup
`A` that contains its centralizer and spans a field `L` over `Z`, where `G ⧸ A` is a `p`-group. If
`p ^ j ∣ i` and the orders `p ^ b` of elements of `Z` with `b ≤ j` are at most `J`, then `p ^ j` is
bounded by `k` and `J` (`primitive_index_bound`). Conjugation is an action of `G ⧸ A` on `L`, and
`i ≤ |G ⧸ A|` (by `finrank_le_primitive_action` in `PrimitiveAction`, as used in `PrimitiveBound`).
By step 2 it is enough to bound the orders of the elements of `G ⧸ A`, which are at most `8 * n * J`
when `J < p ^ j` (`primitive_exponent_bound` in `PrimitiveExponent`). This rests on the following
statement about one unit.

* Let a unit `u` of `M_n(E)` act on a field `L` of characteristic zero in `M_n(E)` as an
  automorphism `σ` with `σ ^ p ^ (t + 1) = 1`, let `u ^ p ^ (t + 1)` be the image of an element `ε`
  of order `p ^ s`, and let `σ ^ p ^ t` move a root of unity in `L`. Then
  `p ^ (t + 1) ≤ 8 * n * p ^ s` (`prime_orbit_bound` in `PrimeOrbit`).
* This is clear if `t < s`. Otherwise the proof shows that `ε`, or `ε ^ 2`, is a norm for a power of
  `σ`, for `p = 2` perhaps after a quadratic extension of `L`, and applies the following fact. If
  `v ∈ M_l(E)`, `l ≥ 1`, acts on `L` as `σ`, where `σ ^ N = 1`, `N ≥ 1`, and some element of `L` is
  fixed by `σ ^ i` only when `N ∣ i`, and if `v ^ N` is the image of a nonzero norm for `σ`, then
  `N ≤ l` (`split_bound` in `CrossedProduct`).
* One may assume that the root of unity that `σ ^ p ^ t` moves has order a power of `p` or a prime
  `q`. In the first case `ε`, or `ε ^ 2`, is the norm of a power of this root (`p_action_le` in
  `PrimeRootAction`). In the second case, if `s = 0`, then `ε = 1` is the norm of `1`. Otherwise
  `cyclic_factor_bound` in `CyclicFactor` constructs an element of norm `ε` using
  `exists_norm_eq_root` in `RootNorm` and Jacobi sums modulo an auxiliary prime (`AuxiliaryPrime`,
  `JacobiProduct`, `JacobiNorm`). For `p = 2` and `s > 0` it first takes a square root of `ε`,
  adjoining one if necessary; this at most doubles the matrix size (`exists_square_extension` in
  `SquareExtension`).

**8. Case (b): a Galois twist (`TwistedExponent`, `TwistNorm`).** In the situation of (b) the order
of `U ⧸ A` is bounded by `r` (`twisted_quotient_bound`), because its elements have order at most `r`
(`twisted_cyclic_bound`). Every class has a representative `u ∈ U` of `p`-power order. If the class
has order `p ^ t`, conjugation by `u` on `L` has that same order, since `A` lies in `L` and contains
its centralizer in `U` (`twisted_exponent_bound`). If `u ^ p ^ t = 1`, it is the norm of `1`.
Otherwise some automorphism of `L` over `K` sends `u ^ p ^ t` to its `b`-th power with `b - 1` prime
to `p`, because `K` has no element of order `p`. By the Skolem–Noether theorem this automorphism is
conjugation by a unit. As the automorphisms of `L` over `K` commute and the centralizer of `L` has
dimension prime to `p` over `L`, comparing `u` with its conjugate shows that `u ^ p ^ t` is a norm
for the action of `u` on `L`. For `t = 0` the bound is immediate; otherwise `split_bound` gives
`p ^ t ≤ r`.

Step 6 uses the commutant formula for commuting actions of two finite-dimensional simple algebras
over the same field on a finite-dimensional vector space, with one algebra central
(`finrank_centralizer_tensor_mul_eq` in `CommutantDimension`).
-/

namespace MathlibExt.GroupTheory.SkewFieldFiniteLinearSolubleKourovka3Problem14Wanted

/-!
Source: Unsolved Problems in Group Theory: The Kourovka Notebook, Problem 3.14 (A. E. Zalesskiĭ).
UnsolvedMath record UM-00700168 (`KOU-3.14`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Matrix groups are subgroups of the unit group of `Matrix (Fin n) (Fin n) T`, `T` a division ring of
characteristic zero in `Type`; `f` depends on `n` only.
-/

/-- Kourovka 3.14 (A. E. Zalesskiĭ): there is a function `f` such that, for every skew field `T`
of characteristic zero and every `n`, every finite group `G` of invertible `n × n` matrices over
`T` has a soluble normal subgroup of index at most `f n`. -/
@[expose] public def finiteSkewLinearGroupSolubleBoundedIndex : Prop :=
  ∃ f : ℕ → ℕ, ∀ (T : Type) [DivisionRing T] [CharZero T] (n : ℕ)
    (G : Subgroup (Matrix (Fin n) (Fin n) T)ˣ), Finite G →
      ∃ H : Subgroup G, H.Normal ∧ Group.IsSolvable H ∧ H.index ≤ f n

open MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal in
/--
Resolved true by Hartley and Shahabi Shojaei (Math. Proc. Cambridge Phil. Soc. 92 (1982)): a finite
group of `n × n` matrices over a skew field of characteristic zero has a soluble normal subgroup of
index bounded by a function of `n`. Source: Unsolved Problems in Group Theory: The Kourovka
Notebook, Problem 3.14 (A. E. Zalesskiĭ); resolution: B. Hartley and M. A. Shahabi Shojaei, Math.
Proc. Cambridge Phil. Soc. 92 (1982), 55-64.
-/
public theorem finiteSkewLinearGroupSolubleBoundedIndex_holds :
    finiteSkewLinearGroupSolubleBoundedIndex := by
  obtain ⟨g, hg⟩ := exists_bound_semisimple_section
  choose F hF using exists_solvable_normal_index_le
  refine ⟨fun n => F (g n), fun T _ _ n G hG => ?_⟩
  have := hG
  refine hF (g n) G fun A W _ _ ι π hι hπ hW => ?_
  have : Finite A := Finite.of_injective ι hι
  exact hg T n A (G.subtype.comp ι) (G.subtype_injective.comp hι) W π hπ hW

end MathlibExt.GroupTheory.SkewFieldFiniteLinearSolubleKourovka3Problem14Wanted
