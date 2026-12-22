# Stable commutator length equals one quarter of the filling norm

Let $G$ be a [group](../../../group-basics/group.md) and let $a$ be an element of the [commutator subgroup](../../../commutators-and-engel-conditions/commutator-subgroup.md) $[G,G]$. With the [Gersten boundary norm](gersten-boundary-norm.md), put

$$
\operatorname{fill}(a)=\lim_{n\to\infty}\frac{\|a^n\|_B}{n}.
$$

Then the [stable commutator length](commutator-length-and-stable-commutator-length.md) of $a$ satisfies

$$
\mathrm{scl}_G(a)=\frac14\operatorname{fill}(a).
$$

## Depends on

- [Gersten boundary norm](gersten-boundary-norm.md)
- [Stable commutator length of an element in the derived subgroup](commutator-length-and-stable-commutator-length.md)
- [Group](../../../group-basics/group.md)
- [Commutator subgroup](../../../commutators-and-engel-conditions/commutator-subgroup.md)

## Proof depends on

- [Gersten boundary norm](gersten-boundary-norm.md)
- [Stable commutator length of an element in the derived subgroup](commutator-length-and-stable-commutator-length.md)

## Expansion

- Prove that an integral $2$-chain $A$ with $\partial A = na$ is realized by an orientable surface $S$ with a map $\pi_1(S) \to G$ sending boundary components to powers of conjugates of $a$, with $\|A_S\|_1 = \|A\|_1$ (stated without proof in Calegari, 2009, proof of Lemma 2.69, p. 35, after Example 1.4, p. 3).
- Prove the inequality $\|A_S\|_1 / n \ge -2\chi(S)/n \ge 4\,\mathrm{scl}(a)$ for such a surface (Calegari, 2009, Theorem 1.14 and Lemma 2.10, cited in the proof of Lemma 2.69, p. 35).

## Sources

- Danny Calegari, *scl*, MSJ Memoirs, vol. 20, Mathematical Society of Japan (2009), [author monograph PDF](https://math.uchicago.edu/~dannyc/books/scl/scl.pdf), Chapter 2, Definition 2.67 and Lemma 2.69, pp. 34–35.
