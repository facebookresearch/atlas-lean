# Nielsen reachability characterizes solvable quadratic word equations

Let $A$ be an alphabet with at least two letters and let $X$ be a set of variables disjoint from $A$. Let $E$ be the word equation $\alpha = \beta$, where $\alpha,\beta \in (A \cup X)^*$ and each variable occurs at most twice in the concatenation $\alpha\beta$. Let $\Rightarrow_{NT}$ be the Nielsen transformation relation of Day and Manea. Then there is a morphism $h : (A \cup X)^* \to A^*$ that fixes every letter of $A$ and satisfies $h(\alpha)=h(\beta)$ if and only if

$$
E \Rightarrow_{NT}^* (\varepsilon = \varepsilon).
$$

Thus solutions are taken in the free monoid $A^*$ and may map variables to the empty word. No length constraint or regular-language constraint is part of this statement.

## Depends on

- [Nielsen transformations of quadratic word equations](nielsen-transformations.md)
- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [Length-directed Levi's lemma](../string-constraints-and-word-equations/levi-of-le.md)

## Expansion

For soundness, the label on each Nielsen step transports every solution of the child equation to a solution of its parent, so a walk ending at $\varepsilon=\varepsilon$ gives a solution of $E$. For completeness, start from a solution of $E$. Erase every variable whose image is empty. Otherwise compare the two nonempty leading images; the length-directed Levi lemma makes one a prefix of the other, which selects a Nielsen step and a solution of the child equation. A length-reducing step shortens the equation, while a length-preserving step shortens the common solution word. The lexicographic pair consisting of these two lengths therefore decreases along the selected branch, which reaches $\varepsilon=\varepsilon$.

This proves that a finite successful branch exists for every solution, not that every rewrite sequence terminates. The reachable Nielsen graph is finite because a transformation introduces no symbol, preserves quadraticity and never increases equation length, but it can contain directed cycles. A graph search that records visited equations therefore terminates. The stronger page [Satisfiability of word equations is in PSPACE](../word-equation-algorithms/satisfiability/word-equation-satisfiability-in-pspace.md) supplies a polynomial-space upper bound for every word equation, and [Regular-ordered equations with regular constraints are PSPACE-complete](regular-ordered-with-regular-constraints-pspace.md) records the separate polynomial-space upper bound for quadratic equations with explicit regular constraints. Neither result adds length constraints to the theorem above.

## Sources

- Joel D. Day and Florin Manea, "On the structure of solution-sets to regular word equations", *Theory of Computing Systems* 68:662–739, 2024, <https://doi.org/10.1007/s00224-021-10058-5>, Section 2 (free-monoid solutions, the assumption $|A| \ge 2$, and quadraticity as at most two occurrences across both sides), Section 3.1 and Remark 3.1 (the transformations and finiteness of the reachable graph), and Theorem 3.3 (the equivalence with reachability of $\varepsilon=\varepsilon$).
