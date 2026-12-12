# The pumping problem for context-free grammars is Π⁰₁-complete

Whether the language of a given context-free grammar satisfies the context-free pumping lemma with a given pumping constant $p$ is undecidable, and complete for $\Pi^0_1$; for languages given by finite automata the question is decidable.

**Pumping with a constant.** A language $L \subseteq \Sigma^*$ *satisfies the context-free pumping lemma with constant* $p \in \mathbb{N}$ if every $z \in L$ with $|z| \ge p$ can be written as $z = uvwxy$ with $u, v, w, x, y \in \Sigma^*$, $|vx| \ge 1$ and $|vwx| \le p$, such that $u v^t w x^t y \in L$ for every $t \ge 0$. Every [context-free language](../../../context-free-languages/grammars-and-pushdown-automata/context-free-languages.md) satisfies it for some $p$ (the Bar-Hillel pumping lemma, in this one-constant form).

**Theorem (Gruber, Holzer and Rauch).** The *pumping problem* for context-free grammars, which asks, given a context-free grammar $G$ and a natural number $p$, whether $L(G)$ satisfies the context-free pumping lemma with constant $p$, is [$\Pi^0_1$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)-complete under many-one reductions, so undecidable (Theorem 15 of the source, with Lemmas 13 and 14).

The constant $p$ is part of the input. For $p = 0$ no word admits such a decomposition, since $|vx| \ge 1$ and $|vwx| \le 0$ are incompatible, so the condition holds exactly when $L = \varnothing$.

## Remarks

The source's claims beyond the statement above. Theorem 11: "Given a context-free grammar $G$ and a natural number $p$, it is undecidable whether for the language $L(G)$ the statement of Lemma 1 for the value $p$ holds. The statement remains valid if a linear context-free grammar and the pumping lemma for linear-context-free languages is considered instead." Theorem 7: "Given a finite automaton $A$ and a natural number $p$, it is decidable whether for the language $L(A)$ the statement of Lemma 1 holds for the value $p$."

## Depends on

- [Context-free languages](../../../context-free-languages/grammars-and-pushdown-automata/context-free-languages.md)
- [The arithmetical class $\Pi_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Pumping lemma for context-free languages](../../../context-free-languages/closure-and-pumping/pumping-lemma-for-context-free-languages/pumping.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every recognizable predicate many-one reduces to the halting set](../../../degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [Halting is undecidable](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [The emptiness index set is Π⁰₁-complete](../../../degrees-and-hierarchies/arithmetical-hierarchy/emptiness-index-set-is-pi01-complete.md)
- [Invalid Turing-machine computation histories form a linear context-free language](invalid-computation-histories.md)
- [A regular language realizing any minimal context-free pumping constant](minimal-pumping-constant-realizable.md)

## Sources

- H. Gruber, M. Holzer and C. Rauch, "The pumping lemma for context-free languages is undecidable", in *Developments in Language Theory (DLT 2024)*, Lecture Notes in Computer Science 14791, Springer, 2024, pp. 141–155, doi:10.1007/978-3-031-66159-4_11; read in the authors' copy at <http://www.hermann-gruber.com/pdf/dlt-2024.pdf>: Lemma 1 (the context-free pumping lemma), Theorem 11 (undecidability, also for linear grammars), Lemma 13, Lemma 14 and Theorem 15 ($\Pi^0_1$-completeness), Theorem 7 (decidability for finite automata) and Table 1, in the numbering of that copy.
