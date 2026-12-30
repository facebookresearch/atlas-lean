# String constraint atoms as finite automata on interleavings

Let $\Sigma$ be a finite alphabet and $X$ a finite set of variables, and put $\Gamma=X\times\Sigma$. The letter $(x,a)$ stands for the tuple with the letter $a$ in the track of $x$ and $\varepsilon$ in all other tracks. For $w\in\Gamma^*$ and $Y\subseteq X$ let $w|_Y$ be the word that is left when all letters outside $Y\times\Sigma$ are deleted, and for $x\in X$ let $w_x\in\Sigma^*$ be the word of the second components of $w|_{\{x\}}$. So $w$ is an interleaving of the words $w_x$.

1. Let $P\subseteq\Sigma^*$ be the language of a nondeterministic finite automaton and $x\in X$. One can compute in polynomial time a nondeterministic finite automaton over $\Gamma$ that accepts $w$ if and only if $w_x\in P$.
2. Let $R\subseteq\Sigma^*\times\Sigma^*$ be the relation of a [transducer](../../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md) and let $x\ne y$ in $X$. One can compute in polynomial time a nondeterministic finite automaton $B$ over $\Gamma$ such that

    - $B$ accepts $w$ if and only if it accepts $w|_{\{x,y\}}$;
    - if $B$ accepts $w$, then $(w_x,w_y)\in R$;
    - for every $(u,v)\in R$ there is a word $w\in(\{x,y\}\times\Sigma)^*$ with $w_x=u$ and $w_y=v$ that $B$ accepts.

The automaton $B$ need not accept all interleavings of $u$ and $v$ for $(u,v)\in R$.

## Depends on

- [Rational relations and transducers](../../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md)
- [Nondeterministic automata on words](../../../automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md)
- [String constraints with concatenation and transducers](../string-constraints-with-concatenation-and-transducers.md)

## Proof depends on

- [Nondeterministic automata with ε-moves](../../../automata-and-formal-languages/regular-languages-and-finite-automata/epsilon-nfa.md), for the transitions of a transducer whose two labels are empty

## Expansion

Compare the construction with the translation of one atom in the article cited below, Lemma 4.3.

## Sources

- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, "String constraints with concatenation and transducers solved efficiently", Proceedings of the ACM on Programming Languages 2 (POPL), Article 4, 2018, doi:[10.1145/3158092](https://doi.org/10.1145/3158092); technical report arXiv:2010.15975v1, <https://arxiv.org/abs/2010.15975v1>, Lemma 4.3: background, for the translation of one atom into an alternating transducer.
- The statement in this form and its proof are derived here.
