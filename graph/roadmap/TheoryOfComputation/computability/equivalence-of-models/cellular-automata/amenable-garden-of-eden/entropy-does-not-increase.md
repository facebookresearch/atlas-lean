# Cellular automata do not increase pattern entropy

Let $G$ be a countable group with a [right Følner sequence](../../../../../Geometry/geometric-group-theory/amenable-groups/folner-sequences/right-folner-sequences.md) $\mathcal F=(F_n)$, let $A,B$ be finite nonempty alphabets, and let $\tau:A^G\to B^G$ be a [cellular automaton](../group-foundations/cellular-automata-on-groups.md). For every nonempty subset $X\subseteq A^G$,

$$
h_{\mathcal F}(\tau(X))\le h_{\mathcal F}(X).
$$

Here, $X$ need not be a subshift.

## Proof sketch

Enlarge a memory set $S$ to contain $1_G$. A pattern of $\tau(X)$ on $F_n$ is determined by a pattern of $X$ on $F_nS$. Splitting off the extra coordinates gives

$$
|\tau(X)_{F_n}|\le |X_{F_nS}|\le |X_{F_n}|\,|A|^{|F_nS\setminus F_n|}.
$$

Take logarithms, divide by $|F_n|$, and use negligible finite thickening before taking the limsup.

## Depends on

- [Cellular automata between subshifts over a group](../group-foundations/cellular-automata-on-groups.md)
- [Pattern entropy along a Følner sequence](pattern-entropy.md)

## Proof depends on

- [Finite thickening is negligible along a right Følner sequence](../../../../../Geometry/geometric-group-theory/amenable-groups/folner-sequences/finite-thickening-is-negligible.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Proposition 5.10, equations (5.14)–(5.15), and its proof.
