# Expected values of nondeterministic Sum- and LimAvg-automata are uncomputable

No algorithm computes, in any representation of numbers with decidable equality, the expected value of a nondeterministic
Sum-automaton or LimAvg-automaton over a Markov chain, nor the distribution of a Sum-automaton, even when the probability measure
is uniform.

Let $\mathcal{A}$ range over nondeterministic [weighted automata evaluated over Markov chains](weighted-automata-evaluated-over-markov-chains.md).

**Theorem.**

1. The expected value and the distribution of nondeterministic Sum-automata are uncomputable, even for the uniform probability
   measure.
2. The expected value of nondeterministic LimAvg-automata, and the value of almost all words when it exists, are uncomputable,
   even for the uniform probability measure.

*Uncomputable* means that no Turing machine computes the quantity in any representation of numbers in which equality of two
represented numbers is decidable (the value $+\infty$ included). The proof (Theorem 7 of the source) is a Turing reduction from the quantitative universality problem for Sum-automata with weights $-1, 0, 1$ (is $\mathcal{A}(w) \le 0$ for every word $w$?); for the distribution it uses the threshold $\lambda = 0$. The source thus rules out exact computation even through representations of irrational numbers;
for LimAvg-automata it gives approximation algorithms in exponential time instead.

## Depends on

- [Weighted automata evaluated over Markov chains](weighted-automata-evaluated-over-markov-chains.md)
- [Uniform letter-or-stop draws on finite words](../part-03/uniform-word-mass.md)
- [Uniform product law on infinite words](../part-03/uniform-word-law.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of min-plus weighted automata over the integers is undecidable](../tropical-automata-and-matrices/universality-of-min-plus-integer-automata.md) (Krob; Almagor, Boker and Kupferman).
- [Singleton probabilities under the finite-word law](../part-03/word-law-singleton.md)
- [Measurability of finite-word values](../part-03/measurable-sum-value.md)
- [A nonnegative function with integral zero vanishes almost everywhere](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md)
- [Bounds on transition weights](../part-02/exists-weight-bounds.md)
- [Infinite Sum values and rejected words](../part-02/sum-value-eq-top-iff.md)
- [Infinite LimAvg values and words without runs](../part-02/lim-avg-value-eq-top-iff.md)
- [Independence of product coordinates](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [Mean of the geometric law](../../../../../Probability/distributions/discrete/geometric-distribution/has-sum-mul-geometric-trials-pmf.md)
- [Strong law of large numbers](../../../../../Probability/distributions/continuous/continuous-distributions-sampling-identities-and/ae-tendsto-sample-mean.md)
- [Expectation of an almost surely constant finite value](../part-03/signed-mean-eq-of-ae-const.md)

## Expansion

Link the almost-sure LimAvg value formula for the reset automaton of a Sum-automaton $\mathcal{A}$ over $\Sigma$:
$\mathbb{E}(\mathcal{A})/(|\Sigma|+1)$, with the expectation taken under the uniform finite-word law. The reset automaton
reads independent uniform letters on the enlarged alphabet. Its only transitions on the new letter are of weight zero
from every final state of $\mathcal{A}$ to every initial state.

## Sources

- J. Michaliszyn and J. Otop, "Non-deterministic weighted automata evaluated over Markov chains", *Journal of Computer and System Sciences* 108:118–136, 2020, doi:10.1016/j.jcss.2019.10.001; Section 4 of the version arXiv:1908.04625v2 (The exact value problems): Theorem 7 with its proof, and Section 6 (exponential-time approximation of LimAvg-automata).
