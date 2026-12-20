# KL projection with a block mean constraint reduces to one letter

Fix a positive reference probability vector $p$ on a finite alphabet, a real score $f$, a
positive blocklength $n$, and a set $A$ of allowed means. Consider all joint laws on words
for which the expected average score belongs to $A$. Their KL costs relative to $p^{\otimes n}$
have the same lower bounds as $nD(q\Vert p)$ over single-letter laws with mean in $A$.
Thus both minimizations have the same infimum; no independence of the competing block law
or convexity of $A$ is required. Relative entropies use natural logs.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §15.2, proof of Theorem 15.9, (15.14)–(15.16), pp. 300–301, for the average-score projection with a half-line constraint; the finite proof permits any set of means. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
