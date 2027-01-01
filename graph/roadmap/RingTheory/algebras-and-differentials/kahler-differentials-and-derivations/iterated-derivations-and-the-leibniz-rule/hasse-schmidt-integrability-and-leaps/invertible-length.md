# Extension by one when the length is invertible in the base

Let $k$ be a commutative ring, $A$ a commutative $k$-algebra, and $m\ge 2$ an integer such that $m\cdot 1_k$ is a unit in $k$. For every Hasse–Schmidt $k$-derivation $D=(D_0,\ldots,D_{m-1})$ of $A$ of length $m-1$, there exists a Hasse–Schmidt $k$-derivation $E=(E_0,\ldots,E_m)$ of $A$ of length $m$ such that $E_r=D_r$ for every $0\le r<m$. Thus it is the prescribed sequence, not just its first component, that extends.

## Depends on

- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)
- [Unit: an element with a two-sided inverse](../../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [Lifting higher derivations through a polynomial presentation](sequences-on-a-quotient.md)
- [Finite higher derivations on a polynomial algebra extend indefinitely](polynomial-integrals.md)
- [Mixed coefficients with an index of one are derivations](mixed-coefficient-derivation.md)
- [A mixed coefficient detects the top component modulo an ideal](mixed-top-coefficient-mod-ideal.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md)
- [Series maps and the group law for higher derivations](composition.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)

## Proof

Write $A=R/I$ for a polynomial $k$-algebra $R$ and an ideal $I$ of $R$; the set of variables need not be finite. Lift $D$ to an $I$-logarithmic sequence of length $m-1$ on $R$, then extend that lift to an infinite Hasse–Schmidt derivation $S$ on $R$. The extension need not preserve $I$ in degrees $m$ and higher.

Use the mixed coefficient $\delta=G^S_{1,m-1}$ of the mixed composition defect of $S$. It is a $k$-derivation of $R$, and $\delta=mS_m+H$ for a $k$-linear differential operator $H$ with $H(I)\subseteq I$. Write $m^{-1}$ for the inverse of $m\cdot 1_k$ in $k$. The length-one sequence $(\operatorname{id}_R,-m^{-1}\delta)$ can be spaced by the substitution $t\mapsto t^m$ to give a length-$m$ sequence $C$ whose only possibly nonzero positive-degree component is $C_m=-m^{-1}\delta$.

Compose the length-$m$ truncation of $S$ on the right with $C$. The coefficients below degree $m$ are unchanged, and the degree-$m$ coefficient is

$$
S_m+C_m=S_m-m^{-1}\delta=-m^{-1}H.
$$

This coefficient preserves $I$. The corrected sequence is therefore $I$-logarithmic through degree $m$ and descends to the required extension on $A$.

## Remarks

If $k$ has prime characteristic $p$ and $p\nmid m$, the image of $m$ is a unit because its residue is a unit in $\mathbb F_p$. The [submodules of integrable first components](integrable-submodules.md) at lengths $m-1$ and $m$ then agree: extension gives one inclusion and truncation gives the other.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), *Journal of Pure and Applied Algebra* 224 (2020), article 106209. In arXiv:1901.03580v1, see §2, Lemma 2.1 and Corollary 2.2, pp. 12–13; the proof above uses the correcting coefficient from §1.4, Lemmas 1.47–1.48, pp. 10–11.
