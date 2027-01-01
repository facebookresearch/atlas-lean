# Logarithmic subgroups and integrable first-component submodules

For a commutative algebra $A$ over a commutative ring $k$, the sequences of any given positive length preserving an ideal $I$ form a subgroup of the Hasse–Schmidt group. For each positive length $n$ (also $n=\infty$), $\operatorname{IDer}_k(A;n)$ is an $A$-submodule of the ordinary $k$-derivations of $A$ into itself. The group operation is on whole sequences; the module structure here is on their first coefficients.

## Depends on

- [Series maps and the group law for higher derivations](composition.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)
- [Submodule](../../../../../Algebra/modules/submodule.md)
- [Subgroup](../../../../../GroupTheory/group-basics/subgroup.md)

## Proof depends on

- [Series maps and the group law for higher derivations](composition.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)

## Remarks

The source's claims beyond the statement above. Let $D$ and $E$ have the same finite length $n$, let $E$ preserve $I$, and let every coefficient of $D$ below the last preserve $I$. Then [the same holds for $D\circ E$](composition-preserves-top-obstruction.md), and its last coefficient is $D_n+H$ with $H$ a $k$-linear map that preserves $I$ (Lemma 1.15, p. 5). In particular, the sequences preserving $I$ are closed under composition; that they are closed under inverses is a separate step of the subgroup proof. For the submodule, composition adds first coefficients, and [scaling the parameter](changes-of-parameter.md) by $a\in A$ multiplies them by $a$ (p. 2).

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §1, Lemma 1.4, p. 3; the operations it uses are on p. 2. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
