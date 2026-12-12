# Normal form of a one-variable word equation

Cancelling equal first symbols, and equal last symbols, from the two sides of a one-variable word equation leaves its solutions unchanged, and either decides the equation or brings it to the form $A_0 X A_1 \cdots X A_{n_{\mathcal A}} = X B_1 \cdots X B_{n_{\mathcal B}}$ with $A_0$ nonempty.

Let $\Gamma$ be an alphabet of constants and $X$ a variable. A one-variable word equation is a pair of words $\mathcal A, \mathcal B \in (\Gamma \cup \{X\})^*$, written $\mathcal A = \mathcal B$. A substitution $S$ assigns a word $S(X) \in \Gamma^*$ to $X$ and extends to $(\Gamma \cup \{X\})^*$ by replacing each occurrence of $X$; it is a solution if $S(\mathcal A) = S(\mathcal B)$. Throughout, only solutions with $S(X) \ne \varepsilon$ are considered, the empty substitution being treated separately. Then:

1. if $\mathcal A$ and $\mathcal B$ begin with the same symbol, a constant or the variable, deleting that symbol from both sides leaves an equation with the same solutions, and the same holds for a common last symbol;
2. if $\mathcal A$ and $\mathcal B$ begin with different constants, or end with different constants, the equation has no solution.

Deleting common first symbols and common last symbols as long as they agree therefore leaves an equation with the same solutions whose two sides begin with different symbols and end with different symbols, and exactly one of the following holds for it:

- both sides are empty, and every substitution is a solution;
- one side is empty and the other is not, and there is no solution, since a nonempty side evaluates to $\varepsilon$ only when it is a nonempty word in $X$ alone and $S(X) = \varepsilon$;
- both sides are nonempty and begin with different constants, or end with different constants, and there is no solution, by 2;
- both sides are nonempty, one of them begins with a constant and the other with $X$, and one of them ends with a constant and the other with $X$; then, after exchanging the two sides if necessary, the equation reads

$$A_0 X A_1 \cdots X A_{n_{\mathcal A}} = X B_1 \cdots X B_{n_{\mathcal B}}$$

  with $A_i, B_j \in \Gamma^*$, $n_{\mathcal A} \ge 0$, $n_{\mathcal B} \ge 1$, $A_0 \ne \varepsilon$, and exactly one of $A_{n_{\mathcal A}}$, $B_{n_{\mathcal B}}$ empty, since one side ends with a constant and the other with $X$.

The words $A_i$ and $B_j$ are the explicit words of the equation, $A_0$ is its first word, and the nonempty one of $A_{n_{\mathcal A}}$, $B_{n_{\mathcal B}}$ is its last word. Beyond the equal first and last symbols cancelled above, the source also assumes that no explicit word other than that empty one is empty, a convention it justifies after its Lemma 4.

## Depends on

- [Ordinary word equation](../../string-constraints-and-word-equations/ordinary-word-equations/word-eq.md)
- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Quadratic, regular and regular-ordered word equations](../restricted-classes-of-word-equations.md)

## Proof depends on

None.

## Sources

- Artur Jeż, "One-Variable Word Equations in Linear Time", *Algorithmica* 74(1):1–48, 2016, <https://doi.org/10.1007/s00453-014-9931-3> (open access), Section 2.1 (p. 5): the two cancellation rules, the form (1) with $A_0$ nonempty and exactly one of the two last explicit words empty, the convention that the remaining explicit words are nonempty, and the exclusion of the substitution $S(X) = \varepsilon$. Preprint: arXiv:1302.3481v2.
