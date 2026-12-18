# Decision problems with bounded head reversals

For an input alphabet $A=\{a_1,\ldots,a_m\}$ listed without repetition, call a
language letter-bounded if it is contained in $a_1^* \cdots a_m^*$ in that order.
A head reversal is a change between leftward and rightward motion, ignoring
stationary moves.

Fix integers $k \ge 2$ and $r \ge 0$ and one class of $k$-head finite automata,
one-way or two-way and deterministic or nondeterministic. The inputs are
automata $B$ of that class in which, on every input word and in every run,
each head makes at most $r$ reversals. The alphabet, listed in its order, is
part of the input. Write $L(B)$ for the language of $B$. Universality means
$L(B)=A^*$ even under the promise, not merely $L(B)=a_1^*\cdots a_m^*$.

Each of the following problems is undecidable without a restriction on the
languages and decidable under the promise that the languages are letter-bounded:

- Given $B$, test whether $L(B)$ is empty, whether it is all of $A^*$, whether
  it is finite, or whether it is infinite.
- Given $B$ and $C$ over the same alphabet, test whether $L(B) \subseteq L(C)$
  or whether $L(B)=L(C)$.

## Depends on

- [Multi-head finite automata](multi-head-finite-automata.md)
- [Letter Block Language](../letter-block-language.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Language tests for multi-head finite automata are not semi-decidable](non-semidecidable-language-tests.md)
- [Decidable predicates are recognizable by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-recognizable-2.md)
- [Semilinear letter counts for reversal-bounded multi-head automata](semilinear-counts-with-bounded-reversals.md)
- [Coefficients in finite-state elimination](../../../automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/elim-coeff.md)
- [Constant terms in finite-state elimination](../../../automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/elim-const.md)
- [Solving a system of language equations](../../../automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/exists-regex-of-system.md)
- [Effective translations between semilinear descriptions and Presburger formulas](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/semilinear-sets-are-the-presburger-definable-sets.md)
- [Quantifier elimination and decision for Presburger arithmetic](../../../../Logic/first-order-logic/quantifier-elimination-for-presburger-arithmetic/quantifier-elimination-for-presburger-arithmetic.md)

## Expansion

Record the effective construction of a description of the accepted block
lengths from the transition table and reversal bound. Lemma 19 gives
semilinearity but does not state this algorithm. The construction needs to
account for stationary moves, end markers and blocks of length zero.

## Sources

- M. Holzer, M. Kutrib and A. Malcher, [*Multi-Head Finite Automata: Characterizations, Concepts and Open Problems*](https://arxiv.org/pdf/0906.3051v1), EPTCS 1 (2009), 93–107, §4.1, Definition 18 on p. 99 and Theorem 20 on p. 100.
