# Head displacement of a composite of reversible machines

Let $d,k\ge 1$ and $n\ge 2$ be integers. Use sites $\mathbb Z^d$, alphabet $\Sigma=\{0,\ldots,n-1\}$ and states $Q=\{1,\ldots,k\}$. A moving-head machine acts by a finite local rule on configurations $(x,q,h)$ consisting of a tape $x:\mathbb Z^d\to\Sigma$, state $q\in Q$ and head position $h\in\mathbb Z^d$.

For a reversible moving-head machine $T$, let $v_T(x,q)$ be the head position of $T(x,q,0)$: the displacement of a head that starts at the origin. Write $C(x,q,h)=(u,q)$, where $u(i)=x(h+i)$. The moving-tape map associated to $T$ is $S_T(x,q)=C(T(x,q,0))$: after the step the new head is the origin.

Let $T$ and $U$ be reversible moving-head machines, and let $T\circ U$ apply $U$ first. For every tape $x$ and state $q$,

$$
v_{T\circ U}(x,q)=v_U(x,q)+v_T(S_U(x,q)).
$$

The displacement of $T$ is taken at the centered output $S_U(x,q)$, not at the original pair $(x,q)$.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Configurations and translation shifts](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/group-configurations.md)

## Proof depends on

None.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): proof of Lemma 2.23, p. 15, for reversible moving-tape machines; Definition 2.13, p. 12, and Corollary 2.18, p. 13, for the passage from moving heads. The paper's shift indicator (Section 2.2, p. 11) is minus the head displacement used here.
