# Average movement is a homomorphism on reversible machines

Let $d,k\ge 1$ and $n\ge 2$ be integers. Use the full tape space $\Sigma^{\mathbb Z^d}$ with $\Sigma=\{0,\ldots,n-1\}$ and states $Q=\{1,\ldots,k\}$. For a reversible moving-head machine $T$, let $v_T(x,q)$ be the new head position when the initial head is at $0$, the tape is $x$ and the state is $q$. Use head displacement as the sign convention. Give $\Sigma^{\mathbb Z^d}\times Q$ the product topology of discrete factors and the uniform product probability measure $\mu$: the state and all tape symbols are independent and uniform. A prescribed state and prescribed symbols on a finite set $F$ have joint probability $1/(k n^{|F|})$.

The average movement

$$
\alpha(T)=\int_{\Sigma^{\mathbb Z^d}\times Q}v_T(x,q)\,d\mu(x,q)
$$

is a group homomorphism from the group of reversible machines under composition to $(\mathbb Q^d,+)$. In particular, $\alpha(T\circ U)=\alpha(T)+\alpha(U)$ for reversible machines $T,U$.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Multiplication-preserving maps and group homomorphisms](../../../semigroups-and-monoids/group-homomorphism.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Product measure for an arbitrary family of probability spaces](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/infinite-pi.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Finite patterns and cylinders](../../../../TheoryOfComputation/equivalence-of-models/cellular-automata/group-foundations/finite-patterns-and-cylinders.md)

## Proof depends on

- [Head displacement of a composite of reversible machines](displacement-of-a-composite-machine.md)
- [Centering the tape preserves and reflects injectivity and surjectivity](centering-preserves-injectivity-and-surjectivity.md), so that the moving-tape map of a reversible machine is injective
- [Injectivity and reversibility for moving-tape machines](moving-tape-injectivity-criterion.md), so that this map preserves $\mu$
- [Integral is invariant under a measure-preserving map](../../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/kingman-s-subadditive-ergodic-theorem/integral-comp-measure-preserving.md)
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)
- [Expectation of a function of a finite-valued random variable](../../../../Probability/hypothesis-testing/score-wald-and-likelihood-ratio-tests/pearson-s-chi-square-goodness-of-fit-test/integral-comp-eq-sum-of-measure-real-pre.md), for rationality: $v_T$ depends only on the state and the symbols in a finite read window

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): Section 2.3, pp. 13–15, especially Theorem 2.19, p. 14, and Lemma 2.23, p. 15; Corollary 2.18, p. 13. The statement uses the corresponding moving-head group. The paper averages the shift indicator (Definition 2.22, p. 14, and Section 2.2, p. 11), which is minus the head displacement used here.
