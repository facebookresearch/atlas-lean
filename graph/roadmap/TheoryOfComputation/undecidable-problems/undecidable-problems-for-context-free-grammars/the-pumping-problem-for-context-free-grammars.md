# The pumping problem for context-free grammars is Π⁰₁-complete

Whether the language of a given context-free grammar satisfies the context-free pumping lemma with a given pumping constant $p$ is undecidable, and complete for $\Pi^0_1$; for languages given by finite automata the question is decidable.

**Pumping with a constant.** A language $L \subseteq \Sigma^*$ *satisfies the context-free pumping lemma with constant* $p \in \mathbb{N}$ if every $z \in L$ with $|z| \ge p$ can be written as $z = uvwxy$ with $u, v, w, x, y \in \Sigma^*$, $|vx| \ge 1$ and $|vwx| \le p$, such that $u v^t w x^t y \in L$ for every $t \ge 0$. Every [context-free language](../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md) satisfies it for some $p$ (the Bar-Hillel pumping lemma, in this one-constant form).

**Theorem (Gruber, Holzer and Rauch).** The *pumping problem* for context-free grammars, which asks, given a context-free grammar $G$ and a natural number $p$, whether $L(G)$ satisfies the context-free pumping lemma with constant $p$, is [$\Pi^0_1$](../../models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)-complete under many-one reductions, so undecidable (Theorem 15 of the source, with Lemmas 13 and 14).

The undecidability, stated separately as Theorem 11, also holds for linear context-free grammars with the pumping lemma for linear context-free languages.

The constant $p$ is part of the input. For $p = 0$ no word admits such a decomposition, since $|vx| \ge 1$ and $|vwx| \le 0$ are incompatible, so the condition holds exactly when $L = \varnothing$. When the language is given by a finite automaton, the pumping problem for this lemma is decidable (Theorem 7 of the source).

## Depends on

- [Context-free languages](../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)
- [The arithmetical class $\Pi_n$](../../models-of-computation-and-computability/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Pumping lemma for context-free languages](../../automata-and-formal-languages/context-free-closure-pumping-and-extensions/pumping-lemma-for-context-free-languages/pumping.md)
- [Decidability by multi-stack machines](../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every recognizable predicate many-one reduces to the halting set](../../models-of-computation-and-computability/degrees-and-hierarchies/completeness-of-the-halting-set/many-one-reducible-halting-set.md)
- [Halting is undecidable](../../models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

Hardness is a many-one reduction from the emptiness problem for Turing machines. For a machine $M$, the set $\mathrm{INVAL}(M)$ of strings that are not valid accepting computations of $M$ is context-free, and it is all of $\Sigma^*$ exactly when $L(M) = \varnothing$. With a regular language $T_p$ whose minimal pumping constant is $p$ for some $p \ge 2$, so that it does not satisfy the lemma with constant $1$, a homomorphism $h$ doubling every letter and a new symbol $\#$, the language $L_M = h(\Sigma^*) \# T_p \cup h(\mathrm{INVAL}(M)) \# \Sigma^+ \cup \Sigma^* \# \cup \#^*$ is context-free and its grammar $G_M$ is computable from $M$; $L_M$ satisfies the lemma with constant $1$ exactly when $L(M) = \varnothing$. The problem lies in $\Pi^0_1$ because negative instances can be recognized: a machine guesses a word $z \in L(G)$ with $|z| \ge p$, checks membership with the CYK algorithm, and for each of the finitely many admissible decompositions $z = uvwxy$ searches for an exponent $t$ with $u v^t w x^t y \notin L(G)$. A good expansion links pages for the $\Pi^0_1$-completeness of emptiness for Turing machines (as used in Lemma 13 and Theorem 15 of the source), for the context-freeness of $\mathrm{INVAL}(M)$, and for a regular language $T_p$ with minimal pumping constant $p \ge 2$.

## Sources

- H. Gruber, M. Holzer and C. Rauch, "The pumping lemma for context-free languages is undecidable", in *Developments in Language Theory (DLT 2024)*, Lecture Notes in Computer Science 14791, Springer, 2024, pp. 141–155, doi:10.1007/978-3-031-66159-4_11; read in the authors' copy at <http://www.hermann-gruber.com/pdf/dlt-2024.pdf>: Lemma 1 (the context-free pumping lemma), Theorem 11 (undecidability, also for linear grammars), Lemma 13, Lemma 14 and Theorem 15 ($\Pi^0_1$-completeness), Theorem 7 (decidability for finite automata) and Table 1, in the numbering of that copy.
