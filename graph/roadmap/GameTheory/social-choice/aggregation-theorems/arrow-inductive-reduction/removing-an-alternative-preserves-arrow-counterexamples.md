# Removing an alternative preserves counterexamples to Arrow's theorem

Let $N$ be any set of voters, possibly empty or infinite. Let $O$ and $O'$ be finite sets of alternatives with $|O'| \ge 3$ and $|O| = |O'| + 1$.

For either set of alternatives, a [social welfare function](../../arrow-s-impossibility-theorem/social-welfare-function.md) assigns a strict total order (the social ranking) to every profile of strict total orders, one per voter. Consider three conditions:

- **[Pareto](../../arrow-s-impossibility-theorem/is-pareto.md):** For every profile and all alternatives $a,b$, if all voters rank $a$ above $b$, so does the social ranking.
- **[Independence of irrelevant alternatives](../../arrow-s-impossibility-theorem/is-iia.md):** For any two profiles and all alternatives $a,b$, if each voter ranks $a$ above $b$ in the first profile exactly when they do in the second, the same holds for the two social rankings.
- **Non-[dictatorship](../../arrow-s-impossibility-theorem/is-dictatorial.md):** No voter has the property that at every profile and for all alternatives $a,b$, whenever that voter ranks $a$ above $b$, so does the social ranking.

If there is a social welfare function satisfying all three conditions for voters $N$ and alternatives $O$, then there is one satisfying all three for the same voters $N$ and alternatives $O'$.

## Remarks

The source's claims beyond the statement above.

Lin and Tang consider a finite set of $n \ge 2$ voters (AAAI 2008, Lemma 1). The source constructs the new function explicitly in the proof of Lemma 1; that construction is not stated here.

## Sources

- F. Lin and P. Tang, "Computer-Aided Proofs of Arrow's and Other Impossibility Theorems", *Proceedings of the 23rd AAAI Conference on Artificial Intelligence* (AAAI 2008), the version read here, on F. Lin's page: <https://cse.hkust.edu.hk/faculty/flin/papers/arrow-aaai08.pdf>; journal version P. Tang and F. Lin, "Computer-aided proofs of Arrow's and other impossibility theorems", *Artificial Intelligence* (2009), <https://doi.org/10.1016/j.artint.2009.02.005>. Lemma 1 and its proof in the AAAI 2008 paper.
