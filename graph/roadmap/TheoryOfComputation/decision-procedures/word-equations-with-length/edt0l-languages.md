# EDT0L languages

Let $A$ be a finite alphabet containing a symbol $\#$, and let $\mathrm{End}(A^*)$ be the monoid of endomorphisms of the free monoid $A^*$ under composition. A language $L \subseteq A^*$ is *EDT0L* if there is a rational subset $\mathcal R$ of $\mathrm{End}(A^*)$, that is, the set of products $h_1 \cdots h_k$ labelling the accepting paths of a nondeterministic finite automaton whose transitions are labelled by endomorphisms in a finite subset of $\mathrm{End}(A^*)$, such that $L = \{h(\#) \mid h \in \mathcal R\}$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. In the source's words, an EDT0L language "is given by a nondeterministic finite automaton (NFA), where transitions are labeled by endomorphisms in a free monoid which contains a symbol $\#$. Such an NFA defines a rational language $\mathcal R$ of endomorphisms, and the condition on $L$ is that $L = \{h(\#) \mid h \in \mathcal R\}$." The source states that EDT0L is a proper subclass of the indexed languages. The classical definition of EDT0L systems by finitely many tables of endomorphisms (Rozenberg and Salomaa) is not used on this page.

## Sources

- Laura Ciobanu, Volker Diekert and Murray Elder, "Solution sets for equations over free groups are EDT0L languages", Automata, Languages, and Programming (ICALP 2015), LNCS 9135, pp. 134–145, <https://doi.org/10.1007/978-3-662-47666-6_11>; read as the ICALP version arXiv:1502.03426v3: the abstract (EDT0L is "a proper subclass of indexed languages") and the Introduction and main results (the description of an EDT0L language by an NFA over endomorphisms).
