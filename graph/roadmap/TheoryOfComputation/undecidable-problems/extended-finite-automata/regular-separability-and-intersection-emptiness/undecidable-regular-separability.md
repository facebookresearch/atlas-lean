# Regular separability is undecidable for incrementing automata with pseudo-reset predicates

Consider two incrementing automata over the same finite alphabet. Each starts with a zero counter
and can add zero or one on an edge. Each acceptance predicate is presented by a binary reset VASS
and consists of the numerical values of its accepted words. There is no algorithm that decides for
all such pairs, with languages $L_1,L_2$, whether some regular language $S$ satisfies
$L_1\subseteq S$ and $S\cap L_2=\varnothing$.

## Proof idea

Given a reset VASS language $L$, the authors use a rational transduction to obtain
$K=\{10^{|w|}:w\in L\}$. The binary values of these words are powers of two, and $K$ is infinite
exactly when $L$ is. Their two unary languages are

$$
K_1=\{a^{\nu(u)}:u\in K\},\qquad K_2=\{a^n:n\in\mathbb N\setminus 2^{\mathbb N}\}.
$$

The lengths are disjoint. By the unary separation criterion, these languages are regularly separable
exactly when $K_1$ is finite, that is, exactly when $L$ is finite. A decision procedure for regular
separability would therefore decide the infinity problem.

## Depends on

- [Incrementing automata over numerical predicates](incrementing-automata.md)
- [Numerical predicates presented by binary reset VASS](pseudo-reset-vass-predicates.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Infinitude of a reset VASS language is undecidable](reset-vass-language-infinity.md)
- [Effective closure operations for reset VASS languages](reset-vass-closure.md)
- [Unary separation when one side contains all nonpowers of two](unary-separation-away-from-powers-of-two.md)
- [The binary predicate for the nonpowers in the unary reduction](binary-presentation-of-nonpowers.md)

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, Theorem 4.1 and proof of Lemma 4.6, pp. 51:6–51:7.
