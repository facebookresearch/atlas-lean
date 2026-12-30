# Average movement is a homomorphism on reversible machines

Let $d,k\ge 1$ and $n\ge 2$ be integers. Use the full tape space $\Sigma^{\mathbb Z^d}$ with $\Sigma=\{0,\ldots,n-1\}$ and states $Q=\{1,\ldots,k\}$. For a reversible moving-head machine $T$, let $v_T(x,q)$ be the new head position when the initial head is at $0$, the tape is $x$ and the state is $q$. Use head displacement as the sign convention. Give $\Sigma^{\mathbb Z^d}\times Q$ the product topology of discrete factors and the uniform product probability measure $\mu$: the state and all tape symbols are independent and uniform. A prescribed state and prescribed symbols on a finite set $F$ have joint probability $1/(k n^{|F|})$.

Under the identification with the moving-tape group, the average movement

$$
\alpha(T)=\int_{\Sigma^{\mathbb Z^d}\times Q}v_T(x,q)\,d\mu(x,q)
$$

is a group homomorphism from the group of reversible machines under composition to $(\mathbb Q^d,+)$. In particular, $\alpha(T\circ U)=\alpha(T)+\alpha(U)$ for reversible machines $T,U$.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Finite patterns and cylinders](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/finite-patterns-and-cylinders.md)

## Proof depends on

- [The two machine models are isomorphic for a nontrivial full shift](moving-head-and-moving-tape-isomorphism.md)
- [Injectivity and reversibility for moving-tape machines](moving-tape-injectivity-criterion.md)

## Expansion

Separate the displacement rule for a composite from the invariance of the uniform product measure under the centered action. Account for rationality using the finite read window and the probabilities of the associated cylinders.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): Section 2.3, pp. 13–15, especially Theorem 2.19, p. 14, and Lemma 2.23, p. 15; Corollary 2.18, p. 13. The statement uses the corresponding moving-head group.
