# The Σ₁ theory of the subword ordering with constants is undecidable

Whether an existential sentence about finite words ordered by the subsequence relation, with every word available as a constant, is true is undecidable already over a two-letter alphabet, and already when only three variables are not bounded in their number of letter alternations.

**Setting.** For a finite alphabet $A$, the [first-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md) with constants, $\mathrm{FO}(A^*, \sqsubseteq, w_1, \dots)$, has domain $A^*$, the subsequence ordering $\sqsubseteq$, and a constant for each word. Its $\Sigma_1$ fragment consists of the existential formulas $\exists x_1 \cdots \exists x_k\, \psi$ with $\psi$ quantifier-free. For $A = \{a_1, \dots, a_n\}$, a variable is *alternation bounded* if it ranges over $(a_1^* \cdots a_n^*)^\ell$ for some fixed $\ell \in \mathbb{N}$; the fragment $\Sigma_{1,3}$ consists of the $\Sigma_1$ formulas in which at most three variables are not alternation bounded. The *truth problem* asks whether a given sentence holds in $A^*$.

**Theorem (Halfon, Schnoebelen and Zetzsche).** Let $|A| \geq 2$ and $a \in A$. For every recursively enumerable set $S \subseteq \mathbb{N}$ there is a $\Sigma_{1,3}$ formula $\varphi(x)$ of $\mathrm{FO}(A^*, \sqsubseteq, w_1, \dots)$ whose set of solutions is $\{a^k : k \in S\}$ (Theorem 3.3). Consequently, for every fixed alphabet with at least two letters, the truth problem for $\Sigma_1$ sentences, and even for $\Sigma_{1,3}$ sentences, is undecidable.

The thresholds are sharp in the source's sense: the $\Sigma_{1,2}$ fragment is decidable, and if every variable is alternation bounded the full first-order theory is decidable.

## Depends on

- [First-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Piecewise testable languages are quantifier-free definable](piecewise-testable-quantifier-free.md)
- [Strict letter-count comparison via a unary subword](strict-letter-count-comparison.md)
- [A unary word and its marked predecessor are definably related](unary-to-marked-predecessor.md)
- [Equal letter counts on binary words with a final marker](equal-letter-counts-on-marked-words.md)

## Expansion

The proof codes a nonnegative integer $k$ by the word $a^k$. Its initial steps are quantifier-free tests for piecewise testable languages, strict comparison of letter counts, a marked-predecessor relation for unary words, and equality of letter counts for binary words ending in $b$.

The remaining steps of Theorem 3.3 are to pass from DPRM to the equation normal form of Theorem 3.2 (projection onto $x_0$ of a finite system over $x_0,\ldots,x_m$ with equations $x_i=x_j+x_k$, $x_i=x_j\cdot x_k$, and $x_i=1$, where all indices lie between $0$ and $m$); to build unary successor, unrestricted same-letter counting, and the concatenation predicates; and to obtain the exponent arithmetic within the three-variable alternation budget. Multiplication uses both equality of counts of different letters and Fact 3.1: if a nonempty word $p$ is not a proper power, then $pw=wp$ exactly when $w$ is a nonnegative power of $p$. The resulting predicates are assembled into the finite equation system, and membership in a recursively enumerable nonrecursive set is reduced to sentence truth.

The single-constant refinement is a separate argument in Section 3.1, Theorem 3.5. It replaces the finitely many constants needed by the arithmetic formulas with definitions from a fixed binary word $W$, using reconstruction from length and strict subwords, and gives a reduction to $\Sigma_{1,3}$ truth with $W$ as the only named word. The earlier undecidability result of Karandikar and Schnoebelen concerns [the pure $\Sigma_2$ theory](sigma-2-theory-of-the-subword-ordering-is.md) and is historical context, not a premise of the existential result.

## Sources

- Simon Halfon, Philippe Schnoebelen and Georg Zetzsche, "Decidability, complexity, and expressiveness of first-order logic over the subword ordering", in *32nd Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2017)*, IEEE, 2017, pp. 1–12, doi:10.1109/LICS.2017.8005141; read as arXiv:1701.07470v2, <https://arxiv.org/abs/1701.07470v2>: Section 2 (subwords, the logics and the fragments $\Sigma_{i,j}$), Theorem 3.3 in Section 3.1 (the $\Sigma_{1,3}$ fragment) with Theorem 3.2, its statement of the DPRM theorem, and Theorem 3.5 (a single constant), and the abstract (decidability of $\Sigma_{1,2}$ and of the alternation-bounded theory) of arXiv:1701.07470v2.
