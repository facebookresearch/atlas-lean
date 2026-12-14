# Characterizations of modules with chain conditions

Let $R$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
which is a [local ring](../../local-rings-and-residue-fields/local-ring.md), with maximal ideal
$\mathfrak m$ and [residue field](../../local-rings-and-residue-fields/residue-field-local-ring.md)
$\kappa$. Let $E$ be an [injective hull](injective-hull.md) of $\kappa$ over $R$.
For an $R$-module $M$, write $M[\mathfrak m] = \{x \in M : \mathfrak m x = 0\}$.

For every $R$-module $M$, the following conditions are equivalent:

1. $M$ satisfies the [ascending chain condition](../../../noetherian-and-artinian-rings/noetherian-acc.md).
2. $M$ is a [finite $R$-module](../../../modules/finitely-generated-module.md).
3. There exist nonnegative integers $n$ and $m$ and an exact sequence

   $$
   R^{\oplus m} \longrightarrow R^{\oplus n} \longrightarrow M \longrightarrow 0.
   $$

For every $R$-module $M$, the following conditions are also equivalent:

1. $M$ satisfies the [descending chain condition](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-module.md).
2. $M$ is $\mathfrak m$-power torsion, meaning that for every $x \in M$ there is a
   nonnegative integer $r$ with $\mathfrak m^r x = 0$, and
   $\dim_\kappa(M[\mathfrak m]) < \infty$.
3. There exist nonnegative integers $n$ and $m$ and an exact sequence

   $$
   0 \longrightarrow M \longrightarrow E^{\oplus n} \longrightarrow E^{\oplus m}.
   $$

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md)
- [Injective hull of a module](injective-hull.md)
- [A module is Noetherian iff every increasing chain of submodules stabilizes](../../../noetherian-and-artinian-rings/noetherian-acc.md)
- [Finitely generated module](../../../modules/finitely-generated-module.md)
- [Artinian module](../../../noetherian-and-artinian-rings/artinian-rings-and-modules/artinian-module.md)

## Proof depends on

- [Finite generation and finite presentation over a Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/finite-presentations.md)
- [Finitely generated modules over a Noetherian ring are Noetherian](../../../noetherian-and-artinian-rings/finitely-generated-module-noetherian.md)
- [Nakayama's lemma for finitely generated submodules](../../nakayama-lemma.md)
- [Endomorphisms of the injective hull of the residue field](matlis-endomorphism-ring.md)
- [Adic completion of a Noetherian ring is Noetherian](../../adic-completion/is-noetherian-ring-of-is-noetherian-ring.md)

## Expansion

Proof inputs:
- Prove that every $\mathfrak m$-power torsion $R$-module $M$ with $\dim_\kappa(M[\mathfrak m]) < \infty$ embeds into a finite direct sum of copies of $E$ (cited as `lemma-torsion-submodule-sum-injective-hulls` in the proof of Stacks Lemma 47.7.7).
- Prove that $E$ satisfies the descending chain condition (Stacks Lemma 47.7.6), using that $E$ is $\mathfrak m$-power torsion (cited as `lemma-union-artinian`).
- Prove that a $\kappa$-vector space satisfying the descending chain condition is finite dimensional, and that the descending chain condition passes to submodules, quotients and finite direct sums.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), Lemma 47.7.7 and its proof; Lemma 47.7.6 and its proof, <https://stacks.math.columbia.edu>.
