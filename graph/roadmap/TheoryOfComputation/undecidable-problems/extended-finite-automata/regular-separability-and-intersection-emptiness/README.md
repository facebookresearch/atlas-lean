# Regular separability and intersection emptiness

Given finite descriptions of two languages $K,L$ over the same alphabet, intersection emptiness asks
whether $K\cap L=\varnothing$. Regular separability asks for a stronger certificate of disjointness:
does a regular language $S$ contain $K$ and avoid $L$?

Thinniyam and Zetzsche exhibit a single class with decidable intersection emptiness but undecidable
regular separability (Theorem 4.1). Its machines count increments while reading the input, and at
acceptance test whether a binary reset VASS represents the final count. The decision procedure
expresses a common word as an arithmetic constraint. The undecidability reduction instead encodes a
language's word lengths as powers of two: a regular unary separator cannot follow infinitely many of
those lengths while avoiding all the lengths between them.

## The two decisions

- [Intersection emptiness is decidable for incrementing automata with pseudo-reset predicates](decidable-intersection-emptiness.md)
- [Regular separability is undecidable for incrementing automata with pseudo-reset predicates](undecidable-regular-separability.md)

## The machines

- [Languages of reset vector addition systems with states](reset-vass-languages.md)
- [Numerical predicates presented by binary reset VASS](pseudo-reset-vass-predicates.md)
- [Incrementing automata over numerical predicates](incrementing-automata.md)
- [Unary transducer normal form for incrementing automata](unary-transducer-normal-form.md)

## Deciding intersection emptiness

- [Effective closure operations for reset VASS languages](reset-vass-closure.md)
- [Coverability for Petri nets with reset arcs](reset-net-coverability.md)
- [Emptiness of a reset VASS language is decidable](reset-vass-emptiness.md)
- [Encoding positive existential solution sets by reset VASS](binary-solution-encodings.md)
- [Decidability of positive existential arithmetic with pseudo-reset predicates](positive-existential-truth.md)
- [Effective semilinearity of finite-automaton Parikh images](effective-semilinearity-of-automata.md)
- [Constructing length formulas for unary transducers](unary-length-formulas.md)

## Reducing infinitude to regular separability

- [The boundedness reduction for nets with reset arcs](reset-boundedness-reduction.md)
- [Boundedness of reset VASS is undecidable](reset-vass-boundedness.md)
- [Infinitude of a reset VASS language is undecidable](reset-vass-language-infinity.md)
- [Unary separation when one side contains all nonpowers of two](unary-separation-away-from-powers-of-two.md)
- [The binary predicate for the nonpowers in the unary reduction](binary-presentation-of-nonpowers.md)

## The reverse separation

The reverse separation uses **two different classes** (Theorem 5.2). Let $\mathcal H$ consist of the
languages accepted by a higher-order pushdown automaton of some finite order. The second class
consists of incrementing automata testing predicates of the form

$$
(\mathbb N\setminus 2^{\mathbb N})\;\cup\;\{2^{\nu(w)}:w\in L\},
\qquad L\in\mathcal H,\quad L\subseteq\{0,1\}^*.
$$

Here $2^{\mathbb N}=\{2^j:j\in\mathbb N\}$ and $\nu$ reads a word as a binary numeral. With the
first input from $\mathcal H$ and the second from this incrementing class, regular separability is
decidable and intersection emptiness is undecidable. Thus neither problem uniformly reduces to the
other even for full trios, language classes effectively closed under rational transductions. The
earlier correspondence the authors describe was for full trios, not for arbitrary language classes.

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, §§1–2 (full trios and the decision problems), Lemma 3.2, Theorem 4.1, Definition 5.1 and Theorem 5.2.
- R. S. Thinniyam and G. Zetzsche, [full version, arXiv:1908.04038v1](https://arxiv.org/abs/1908.04038v1) (the full version cited in the proofs).
