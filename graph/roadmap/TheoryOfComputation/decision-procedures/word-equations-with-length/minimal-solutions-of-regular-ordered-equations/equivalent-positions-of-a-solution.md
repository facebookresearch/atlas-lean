# Equivalent positions of a solution

Two positions of a solution word are equivalent when the equation forces them to carry the same letter through the repeated occurrences of its variables.

Let $h$ be a [solution](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md) of a word equation $\alpha=\beta$ with $\alpha,\beta\in(A\cup X)^*$, let $H=h(\alpha)=h(\beta)$ and let $N=|H|$. An occurrence of a symbol $s\in A\cup X$ in $\alpha$, say $\alpha=\gamma s\delta$, *covers* the positions $|h(\gamma)|+1,\dots,|h(\gamma)|+|h(s)|$ of $H$, and the $d$-th of them has *offset* $d$ in this occurrence. Occurrences in $\beta$ cover positions in the same way. So every position of $H$ is covered by exactly one occurrence in $\alpha$ and by exactly one in $\beta$.

The *equivalence of positions* is the smallest equivalence relation on $\{1,\dots,N\}$ for which two positions are equivalent whenever they have the same offset in two occurrences of the same variable, on the same side or on different sides. A class *contains a constant* if at least one of its positions is covered by an occurrence of a constant in $\alpha$ or in $\beta$.

Equivalent positions carry the same letter of $H$.

## Depends on

- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Expansion

A good expansion starts by comparing the equivalence relation with the sequences of positions in the source at the locator below. It then has a page for the positions that an
occurrence covers, with their offsets, and one for the fact that equivalent positions carry the same letter.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "The Hardness of Solving Simple Word Equations", 42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Section 4, where chains of corresponding positions are used for equations in which every variable occurs at most twice (not read; unverified). The formulation as an equivalence relation is set up here.
