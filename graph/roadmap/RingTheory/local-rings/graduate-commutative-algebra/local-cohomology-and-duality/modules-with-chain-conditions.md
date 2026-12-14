# Characterizations of modules with chain conditions

Let $R$ be a [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
which is a [local ring](../../local-rings-and-residue-fields/local-ring.md), with maximal ideal
$\mathfrak m$ and [residue field](../../local-rings-and-residue-fields/residue-field-local-ring.md)
$\kappa$. Let $E$ be an [injective hull](injective-hull.md) of $\kappa$ over $R$.
For an $R$-module $M$, write $M[\mathfrak m] = \{x \in M : \mathfrak m x = 0\}$.

For every $R$-module $M$, the following conditions are equivalent:

1. $M$ satisfies the [ascending chain condition](../../../noetherian-and-artinian-rings/noetherian-acc.md).
2. $M$ is a finite $R$-module.
3. There exist nonnegative integers $n$ and $m$ and an exact sequence

   $$
   R^{\oplus m} \longrightarrow R^{\oplus n} \longrightarrow M \longrightarrow 0.
   $$

For every $R$-module $M$, the following conditions are also equivalent:

1. $M$ satisfies the descending chain condition.
2. $M$ is $\mathfrak m$-power torsion, meaning that for every $x \in M$ there is a
   nonnegative integer $r$ with $\mathfrak m^r x = 0$, and
   $\dim_\kappa(M[\mathfrak m]) < \infty$.
3. There exist nonnegative integers $n$ and $m$ and an exact sequence

   $$
   0 \longrightarrow M \longrightarrow E^{\oplus n} \longrightarrow E^{\oplus m}.
   $$

## Expansion

Provide the proof omitted for part (1) of Stacks Lemma 47.7.7. For part (2),
provide Nakayama's lemma (cited as `algebra-lemma-NAK`), the result cited as
`lemma-torsion-submodule-sum-injective-hulls` for embeddings into finite direct
sums of $E$, and Lemma 47.7.6 on the descending chain condition for $E$.
Provide the finite dimensionality of a $\kappa$-vector space satisfying the
descending chain condition and preservation of the descending chain condition
under finite direct sums, quotients, and submodules, used in the proof of
Lemma 47.7.7 (Section 47.7).

For the proof of Lemma 47.7.6, provide the endomorphism description for $E$,
Noetherianity of the completion (cited as
`algebra-lemma-completion-Noetherian-Noetherian`), and the $\mathfrak m$-power
torsion of $E$ (cited as `lemma-union-artinian`) (Section 47.7).

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../local-rings-and-residue-fields/local-ring.md)
- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md)
- [Injective hull of a module](injective-hull.md)
- [A module is Noetherian iff every increasing chain of submodules stabilizes](../../../noetherian-and-artinian-rings/noetherian-acc.md)

## Proof depends on

- Stacks Lemma 47.7.7(1), whose proof is omitted.
- Nakayama's lemma, cited as `algebra-lemma-NAK` in the proof of Stacks Lemma 47.7.7.
- The result cited as `lemma-torsion-submodule-sum-injective-hulls` in the proof of Stacks Lemma 47.7.7.
- Stacks Lemma 47.7.6: the injective hull of the residue field satisfies the descending chain condition.
- Finite dimensionality of a $\kappa$-vector space satisfying the descending chain condition (proof of Stacks Lemma 47.7.7).
- Preservation of the descending chain condition under finite direct sums, quotients, and submodules (proof of Stacks Lemma 47.7.7).
- [Endomorphisms of the injective hull of the residue field](matlis-endomorphism-ring.md) (proof of Stacks Lemma 47.7.6).
- Noetherianity of the completion, cited as `algebra-lemma-completion-Noetherian-Noetherian` in the proof of Stacks Lemma 47.7.6.
- The $\mathfrak m$-power torsion of $E$, cited as `lemma-union-artinian` in the proof of Stacks Lemma 47.7.6.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), Lemma 47.7.7 and its proof; Lemma 47.7.6 and its proof, <https://stacks.math.columbia.edu>.
