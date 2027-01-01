# A single marker preserves the individual Thue word problem

Let $\mathcal T$ be a finite Thue system on $S$, let $\mathcal T_q$ be its marked system, and fix a word $\Phi_0$ on $S$. The problem of deciding, given a word $w$ on $S$, whether $w=_{\mathcal T}\Phi_0$ is Turing equivalent to the problem of deciding, given a special word $AqU$ with $A,U$ words on $S$, whether $AqU=_{\mathcal T_q}q\Phi_0$. Here Turing equivalence means Turing reducibility in both directions. Use computable encodings of the input words into the natural numbers with decidable ranges and computable inverses on those ranges, treating invalid codes as negative instances.

## Depends on

- [Collins’s marked Thue system](collins-marked-thue-system.md)
- [Turing reducibility of predicates](../../../../TheoryOfComputation/degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-reducible-pred.md)

## Proof depends on

- [Equality of special Thue words is detected by erasing the marker](collins-marked-word-erasure.md)

## Sources

- Donald J. Collins, "Representation of Turing reducibility by word and conjugacy problems in finitely presented groups", Acta Mathematica 128 (1972), 73–90, doi:10.1007/BF02392160, § 0, Lemma 0.1(i), p. 75.
