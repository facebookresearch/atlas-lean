# Intersection emptiness for relations of deterministic transducers is undecidable

No algorithm decides, given two
[deterministic binary transducers with end marker](deterministic-transducers-with-an-end-marker.md)
$\mathcal{A}$ and $\mathcal{A}'$ over the same alphabets, whether $R(\mathcal{A}) \cap R(\mathcal{A}') = \emptyset$.

The problem stays undecidable for transducers without $\varepsilon$-transitions whose second alphabet is $\{0, 1\}$ and
whose relations are graphs of functions on nonempty words that map a concatenation to the concatenation of
the images.

## Expansion

A good expansion adds the page of the deterministic transducer that accepts, for a list of words
$h_1, \dots, h_m$, the pairs $(i_1 \cdots i_k, h_{i_1} \cdots h_{i_k})$ with $k \ge 1$.

## Depends on

- [Deterministic binary transducer with an end marker](deterministic-transducers-with-an-end-marker.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable over the binary alphabet](../../../../undecidable-problems/post-correspondence-problem/not-tm2-decidable-pcp-bool.md)

## Sources

- The result is derived here from the Post correspondence problem. C. Löding and C. Spinrath, "Decision
  Problems for Subclasses of Rational Relations over Finite and Infinite Words", *Discrete Mathematics &
  Theoretical Computer Science* 21(3), 2019, Article 4,
  doi:[10.23638/DMTCS-21-3-4](https://doi.org/10.23638/DMTCS-21-3-4), Proposition 1 in the numbering of arXiv:1803.06140v5,
  quote it from Rabin and Scott and from Berstel (not read; unverified).
