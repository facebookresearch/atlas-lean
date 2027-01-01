# One repeated variable with a non-repeated variable on each side is in P

Word equations in which at most one variable occurs more than once, and each side contains a variable occurring only once, can be solved in polynomial time.

Let $\Sigma$ be a finite alphabet of constants and $X$ a set of variables. Following Manea, Nowotka and Schmid, a word equation is a pair $(\alpha, \beta) \in (\Sigma \cup X)^+ \times (\Sigma \cup X)^+$, written $\alpha = \beta$, and a solution is a morphism $h : (\Sigma \cup X)^* \to \Sigma^*$ with $h(a) = a$ for every $a \in \Sigma$ and $h(\alpha) = h(\beta)$; variables may be mapped to the empty word. A variable is *repeated* if it occurs at least twice in $\alpha\beta$. Consider the equations $\alpha = \beta$ in which

- at most one variable is repeated, and
- each of $\alpha$ and $\beta$ contains a variable that occurs exactly once in $\alpha\beta$.

Deciding whether such an equation has a solution is in P.

## Depends on

- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)
- [Polynomial time on multi-tape machines](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/p.md)

## Proof depends on

None.

## Proof outline

The source states the theorem for one repeated variable. With no repeated variable the equation is regular and variable disjoint (no variable occurs on both sides), and the source notes that solvability then reduces to the emptiness of the intersection of the pattern languages of the two sides, which are regular languages.

## Sources

- Florin Manea, Dirk Nowotka and Markus L. Schmid, "On the Solvability Problem for Restricted Classes of Word Equations", Developments in Language Theory (DLT 2016), LNCS 9840, pp. 306–318, 2016, <https://doi.org/10.1007/978-3-662-53132-7_25>; read as the author preprint <http://www.mlschmid.de/preprints/conferences/2016_DLT_preprint.pdf>, Section 2 (word equations over nonempty sides, erasing substitutions), Section 3, Theorem 2 and the paragraph before it (variable-disjoint regular equations). The preprint gives no proof of Theorem 2.
- Florin Manea, Dirk Nowotka and Markus L. Schmid, "On the Complexity of Solving Restricted Word Equations", *International Journal of Foundations of Computer Science* 29(5):893–909, 2018, <https://doi.org/10.1142/S0129054118420108>, the abstract, which states the same result; only the abstract was read.
