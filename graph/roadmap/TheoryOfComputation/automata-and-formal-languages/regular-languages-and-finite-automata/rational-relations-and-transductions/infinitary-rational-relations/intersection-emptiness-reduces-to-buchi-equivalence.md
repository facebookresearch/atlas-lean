# Intersection emptiness of deterministic transducers reduces to equivalence of deterministic Büchi transducers

There is an algorithm that, given two
[deterministic binary transducers with end marker](deterministic-transducers-with-an-end-marker.md)
$\mathcal{A}$ and $\mathcal{A}'$ over the same alphabets $\Sigma_1, \Sigma_2$, computes two deterministic Büchi
transducers $\mathcal{B}$ and $\mathcal{B}'$ over the alphabets $\Sigma_1 \cup \{\#\}$ and $\Sigma_2 \cup \{\#\}$ such that

$$
R(\mathcal{A}) \cap R(\mathcal{A}') = \emptyset \iff R_\omega(\mathcal{B}) = R_\omega(\mathcal{B}') .
$$

A **deterministic Büchi transducer** has the same data as a deterministic binary transducer with end marker,
that is, the partition of the states, the initial state, the accepting states and the partial function with the condition
on $\varepsilon$-transitions, except that there is no end marker and that it takes pairs of infinite words as input. It
defines the set $R_\omega(\mathcal{B})$ of the pairs of infinite words for which the infinite run from the initial state consumes both
words completely and visits the set of accepting states infinitely often. Moreover $\mathcal{B}$ and $\mathcal{B}'$ can
be chosen to differ only in their initial states.

## Expansion

A good expansion adds a page for the normal form of a deterministic transducer with end marker that decides, for
every pair of words, whether it is accepted: every run reads both words up to their end markers and
then enters one of two final states.

## Depends on

- [Deterministic binary transducer with an end marker](deterministic-transducers-with-an-end-marker.md)
- [Büchi acceptance condition](../../../../omega-automata-and-games/emptiness-of-b-chi-automata/mem-language-iff.md), for the
  Büchi condition

## Sources

- The result is derived here. The use of one transition structure with two initial states is that of C. Löding
  and C. Spinrath, "Decision Problems for Subclasses of Rational Relations over Finite and Infinite Words",
  *Discrete Mathematics & Theoretical Computer Science* 21(3), 2019, Article 4,
  doi:[10.23638/DMTCS-21-3-4](https://doi.org/10.23638/DMTCS-21-3-4), Section 3, Theorem 2, in the
  numbering of arXiv:1803.06140v5 (not read; unverified).
