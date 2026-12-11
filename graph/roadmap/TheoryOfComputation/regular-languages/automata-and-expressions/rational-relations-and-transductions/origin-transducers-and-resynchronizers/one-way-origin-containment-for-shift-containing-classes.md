# One-way origin containment is undecidable for classes containing all left shifts

Fix any subclass $\mathcal C$ of the bounded regular resynchronizers that contains the $k$-shift
resynchronizer for every nonnegative integer $k$. A $k$-shift has no parameters: an old input
origin $x$ may stay put or move left to any $y$ satisfying $y\le x\le y+k$.

Given two one-way nondeterministic transducers $T_1,T_2$ on nonempty inputs, it is undecidable
whether **some** $R\in\mathcal C$ satisfies $T_1\subseteq R(T_2)$: every origin graph of $T_1$
must be obtained by applying $R$ to a graph of $T_2$. In particular this holds for the full
class of bounded regular resynchronizers and for the class consisting only of the shifts. It
does not assert undecidability for one fixed shift.

On a tape-bounded machine, the lower and upper transducers in the reduction admit a shift
witness. On an unbounded-tape machine, they admit no bounded regular witness at all. These two
cases hold for every class $\mathcal C$ between the shifts and the bounded regular
resynchronizers.

## Depends on

- [Origin semantics of transducers and bounded regular resynchronizers](origin-semantics-of-transducers-and-bounded-regu.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Tape boundedness reduces to containment of the lower transducer in the upper](tape-boundedness-reduces-to-origin-containment.md)
- [Tape boundedness on empty input is undecidable](empty-input-tape-boundedness-is-undecidable.md)

## Sources

- D. Kuperberg and J. Martens, [“Regular Resynchronizability of Origin Transducers Is Undecidable”](https://doi.org/10.4230/LIPIcs.MFCS.2020.58), *MFCS 2020*, LIPIcs 170, article 58. [Full version, arXiv:2002.07558v3](https://arxiv.org/abs/2002.07558v3), §5, Corollary 25 and the proof of Theorem 24.
