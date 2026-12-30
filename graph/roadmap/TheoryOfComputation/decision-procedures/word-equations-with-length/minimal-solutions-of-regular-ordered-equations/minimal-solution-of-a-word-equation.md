# Minimal solution of a word equation

A minimal solution of a word equation is a solution of least length, where variables may be mapped to the empty word.

Let $A$ be an alphabet of constants, $X$ a set of variables and $\alpha=\beta$ a word equation with $\alpha,\beta\in(A\cup X)^*$. A solution is given by a morphism $h:(A\cup X)^*\to A^*$ that fixes every constant and satisfies $h(\alpha)=h(\beta)$; the empty word is allowed as the image of a variable. The *length* of the solution $h$ is $|h(\alpha)|$. The solution $h$ is *minimal* if no solution of the same equation has a smaller length.

The comparison runs over all solutions, erasing ones included. So this is not the [length-minimality](../../word-equation-algorithms/minimal-solutions/length-minimal-solution.md) among nonerasing solutions that is used for general word equations.

## Depends on

- [Solution of a word equation](../../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Expansion

A good expansion starts by checking the definition against the source at the locator below: that the empty word is allowed as the image of a variable, and that the length
of a solution is the length of the solution word. The page can then be linked to a Lean definition.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "The Hardness of Solving Simple Word Equations", 42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Section 2, on erasing substitutions and minimal solutions (not read; unverified).
