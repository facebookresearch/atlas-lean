# Unary transducer normal form for incrementing automata

Let $\mathcal P$ be a class of finitely described numerical predicates, $a$ a letter and $\Sigma$ a
finite alphabet. For $P\subseteq\mathbb N$ put $a^P=\{a^n:n\in P\}$. The languages over $\Sigma$
accepted by incrementing automata over $\mathcal P$ are exactly the finite unions of images
$T(a^P)$, where $P\in\mathcal P$ and $T$ is a rational transduction from $\{a\}^*$ to $\Sigma^*$.
The two descriptions can be converted into one another. In particular the class is a full trio: a
transducer and a description of a language in the class effectively give a description of its image
in the class.

## Proof idea

For each acceptance pair, the authors use the automaton's states as transducer states. An edge reads
$a$ for an increment and $\varepsilon$ for no increment; its output is the original edge label. In
the other direction, a transducer that reads at most one $a$ per edge can count the letters read and
test $P$ at a final state. Composition of rational transductions gives the full-trio assertion.

## Depends on

- [Incrementing automata over numerical predicates](incrementing-automata.md)
- [Rational relations and transducers](../../../regular-languages/automata-and-expressions/rational-relations-and-transductions/rational-relations-and-transducers.md)

## Proof depends on

- [Transducers realize exactly the rational transductions](../../../regular-languages/automata-and-expressions/rational-relations-and-transductions/transducers-realize-exactly-the-rational-transductions.md)
- [Elgot–Mezei composition theorem](../../../regular-languages/automata-and-expressions/rational-relations-and-transductions/elgot-mezei-composition-theorem.md)

## Sources

- R. S. Thinniyam and G. Zetzsche, [“Regular Separability and Intersection Emptiness Are Independent Problems”](https://doi.org/10.4230/LIPIcs.FSTTCS.2019.51), FSTTCS 2019, LIPIcs 150, article 51, Lemma 3.2 and its proof, p. 51:5.
