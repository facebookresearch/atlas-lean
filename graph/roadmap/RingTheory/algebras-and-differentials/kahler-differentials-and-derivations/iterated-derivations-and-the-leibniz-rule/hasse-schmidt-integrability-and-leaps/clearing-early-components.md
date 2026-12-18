# Clearing the early components without changing the final obstruction

Let $k$ be a commutative ring of prime characteristic $p$, $A$ a commutative $k$-algebra and $I\subseteq A$ an ideal. Let $n\ge2$ be an integer such that $\operatorname{IDer}_k(\log I;M-1)=\operatorname{IDer}_k(\log I;M)$ for every $1<M<n$ that is not a power of $p$. Let $G$ be a Hasse–Schmidt derivation of $A$ over $k$ of length $N$ that preserves $I$ through degree $N-1$, and let $1\le e\le f<N$ be integers such that

- $G_i=0$ for $1\le i<e$;
- $N<en$;
- $N\ne jp^s$ for all integers $e\le j\le f$ and $s\ge0$.

Then there is a Hasse–Schmidt derivation $G'$ of length $N$ that preserves $I$ through degree $N-1$, with $G'_i=0$ for $1\le i\le f$ and

$$
(G'_N-G_N)(I)\subseteq I .
$$

Neither $G_N$ nor $G'_N$ is assumed to preserve $I$; the statement says that they fail to do so in the same way.

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Logarithmic integrals of higher derivations](logarithmic-integrals.md)

## Proof depends on

- [Integrating an early component with control of the final operator](extracting-a-first-component.md)
- [Logarithmic subgroups and integrable first-component submodules](integrable-submodules.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md)
- [Extending a spaced sequence to just before the next multiple](extending-across-a-gap-between-multiples.md)
- [Series maps and the group law for higher derivations](composition.md)
- [Right composition by a logarithmic sequence preserves the final obstruction](composition-preserves-top-obstruction.md)

## Expansion

A good expansion first compares the statement with the elimination of the early error terms in the source's proof of its Theorem 4.1, and then removes one component at a time, by composing with a logarithmic sequence whose components are spaced by the index of that component.

## Related results

- [The no-leap condition at nonpower lengths below a bound](nonpower-logarithmic-integrability.md): for $n=p^a$ it is the assumption on $n$ above, and the page defines it for any integer $p\ge2$ and any commutative base ring.

## Sources

- M. de la Paz Tirado Hernández, *Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*, *Journal of Pure and Applied Algebra* 224 (2020), article 106209; in arXiv:1901.03580v1, §4, the proof of Theorem 4.1, pp. 20–22, for the use of such a step (not read; unverified). The form given here and its proof are derived here.
