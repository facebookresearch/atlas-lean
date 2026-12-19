# Encoding two-counter acceptance as equality to zero

Let $M=(Q,\delta,\iota,f)$ be a normalized two-counter machine and $U$ its core inverse semigroup. There exist two finite inverse semigroup presentations $S_i=\mathrm{Inv}\langle X_i\mid T_i\rangle$ for $i=1,2$, with disjoint alphabets

$$
X_i=\{\bot_i,a_i,t_i\}\sqcup\{q_i:q\in Q\},
$$

with the following properties, all for the same pair of presentations:

- The assignments $q\mapsto q_i$ for $q\in Q$ and $t\mapsto t_i$ induce embeddings $\omega_i:U\to S_i$. On signed words the embeddings are computed by replacing each letter by its indexed copy, keeping its sign.
- Every Green $\mathcal R$-class in each of $S_1,S_2,U$ is finite.
- For the amalgamated free product $S=S_1 *_U S_2$, a presentation on $X_1\cup X_2$ is given by $T_1\cup T_2$ together with $t_1=t_2$ and $q_1=q_2$ for each $q\in Q$. The two letters $f_1,f_2$ represent the same absorbing element $0$ of $S$.

For each pair of nonnegative integers $m,n$ the encoding computes the word

$$
w_{m,n}=\bot_1 a_1^m\,\iota_1\,a_2^n\bot_2.
$$

An exponent zero omits just that block of letters. Then $w_{m,n}$ represents $0$ in $S$ if and only if $(m,n)\in\operatorname{Acc}(M)$.

## Depends on

- [Two-counter machines and their normal form](two-counter-machines.md)
- [The core inverse semigroup of a two-counter machine](core-inverse-semigroup.md)
- [Amalgamated free products of presented inverse semigroups](amalgamated-free-product.md)
- [Finite inverse semigroup presentations](../is-finite-semigroup-presentation.md)
- [The inverse semigroup word problem](../semigroup-word-problem.md)
- [Green's relation $\mathcal R$](../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/green-s-relations/greens-r.md)

## Proof depends on

- [Testing equality by mutual acceptance](equality-by-automata.md)

## Expansion

Separate the construction of the two tape presentations from the verification that they work. Check the commuting, test, writing, erasing and finiteness relations against the proposed embeddings, including products of state letters with $t_i$ and its inverse. Prove injectivity and finiteness of the individual tape classes before analyzing the product. In the product, relate finite prefixes of the run to finite approximations of the Schützenberger automaton of $w_{m,n}$, then distinguish the one-vertex automaton of zero from the nonaccepting case. The statement asks for witnesses, not for every choice of tape relations to work.

## Sources

- E. Rodaro and P. V. Silva, *Amalgams of inverse semigroups and reversible two-counter machines*, Journal of Pure and Applied Algebra 217 (2013), read as [arXiv:1105.1905v1](https://arxiv.org/abs/1105.1905v1), §4, Definitions 6–8 and Propositions 2–3, pp. 9–15; §5, the input word on p. 15, Lemma 1, Proposition 4, Theorem 3 and the reduction in the proof of Theorem 4, pp. 16–18.
