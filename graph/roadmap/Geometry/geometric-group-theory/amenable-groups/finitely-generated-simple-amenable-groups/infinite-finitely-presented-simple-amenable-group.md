# An infinite finitely presented simple amenable group, as a statement

This is the statement that there is an infinite finitely presented simple group $G$ satisfying the Følner condition: for every finite $K\subset G$ and $\varepsilon>0$, there is a nonempty finite $D\subset G$ with $|gD\mathbin{\triangle}D|<\varepsilon |D|$ for all $g\in K$. Finite presentation and not only finite generation is essential.

Juschenko and Monod (2013) gave the first finitely generated examples: "Corollary B. There exist finitely generated simple groups that are infinite amenable." The OpenAI preprint cited below gives its own account of the finitely presented question: it writes that "Finite presentation is the obstruction left by those examples", that Button records the question and Juschenko and Monod raise it again, and that it "still appears in Zaremsky's July 2026 problem list". An example has been claimed in that preprint, "An infinite finitely presented simple amenable group" (23 September 2026).

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.SimpleAmenable.main` in the challenge file [lean/ComparatorChallenges/SimpleAmenable.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SimpleAmenable.lean#L15-L17), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SimpleAmenable.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- K. Juschenko and N. Monod, *Cantor systems, piecewise translations and simple amenable groups*, Ann. of Math. (2) 178 (2013), 775–787, <https://doi.org/10.4007/annals.2013.178.2.7>: Section 1 (Corollary B); read in [arXiv:1204.2132](https://arxiv.org/abs/1204.2132).
- OpenAI, *An infinite finitely presented simple amenable group* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-Infinite-Finitely-Presented-Simple-Amenable-Group-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
