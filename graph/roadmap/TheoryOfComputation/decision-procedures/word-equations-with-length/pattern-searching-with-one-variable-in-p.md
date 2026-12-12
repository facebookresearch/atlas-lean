# Pattern searching with one repeated variable is in P

Whether some value of a single variable makes a pattern in that variable a factor of a text in the same variable is decidable in polynomial time.

Let $\Sigma$ be an alphabet of constants and $x$ a variable. For a word $\gamma \in (\Sigma \cup \{x\})^*$ and a word $w \in \Sigma^*$, write $\gamma[x := w]$ for the word obtained by replacing every occurrence of $x$ in $\gamma$ by $w$. The *pattern-searching problem* asks, given $\alpha, \beta \in (\Sigma \cup \{x\})^*$, whether there is a word $w \in \Sigma^*$ such that $\alpha[x := w]$ is a factor of $\beta[x := w]$. This problem is in P.

## Depends on

- [Polynomial time on multi-tape machines](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/p.md)

## Proof depends on

- [Non-cross equations with one repeated variable are in P](non-cross-one-repeated-variable-satisfiability-in-p.md)

## Proof outline

Let $x_2, x_3$ be two distinct fresh variables other than $x$. A word $w$ as required exists exactly when the word equation $x_2\, \alpha\, x_3 = \beta$ has a solution: a solution $h$ gives $w = h(x)$ with $\beta[x := w] = h(x_2)\, \alpha[x := w]\, h(x_3)$, and conversely a factorisation $\beta[x := w] = p\, \alpha[x := w]\, q$ gives the solution $x \mapsto w$, $x_2 \mapsto p$, $x_3 \mapsto q$. Both sides of this equation are non-cross, since between two occurrences of $x$ only constants occur, and $x_2, x_3$ occur once each, so the equation lies in the class that the theorem on non-cross equations with one repeated variable decides in polynomial time; the equation is computed from $\alpha$ and $\beta$ in linear time.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "The Hardness of Solving Simple Word Equations", 42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Section 1 (the pattern-searching problem and its reduction to the equation $x_2 \alpha x_3 = \beta$) and Theorem 22.
