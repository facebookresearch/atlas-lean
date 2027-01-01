# Non-cross equations with one repeated variable are in P

If both sides of a word equation are non-cross and every variable except one fixed variable occurs at most once, satisfiability is decidable in polynomial time. This class contains all one-variable equations.

Fix a variable $x$. Let $\mathcal D$ be the class of word equations $\alpha = \beta$ with $\alpha, \beta \in (\Sigma \cup X)^*$ such that $\alpha$ and $\beta$ are non-cross and every variable other than $x$ occurs at most once in $\alpha\beta$ in total (the variable $x$ may occur any number of times). Solutions map variables to possibly empty words over the constants. The problem of deciding whether a given equation of $\mathcal D$ has a solution is in P.

## Depends on

- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)
- [Polynomial time on multi-tape machines](../../complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/p.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

- [One repeated variable with a non-repeated variable on each side is in P](one-repeated-variable-with-free-variable-on-each-side-in-p.md)
- [Short solutions of non-cross equations with one repeated variable](non-cross-one-repeated-variable-short-solutions.md)

## Expansion

If each side contains a variable other than $x$, then $x$ is the only variable that can occur more than once and each side contains a variable occurring exactly once in $\alpha\beta$, so the result of Manea, Nowotka and Schmid on one repeated variable with a non-repeated variable on each side applies; the source refers to it when both sides contain at least two variables. Otherwise one side, say $\alpha$, has $\mathrm{var}(\alpha) \subseteq \{x\}$. If $\alpha$ contains no variable, every solution maps $\beta$ to the constant word $\alpha$, and the problem is matching the non-cross pattern $\beta$ against $\alpha$, which the source's Section 1 lists as solvable efficiently (after Fernau, Manea, Mercaş and Schmid).

If $\mathrm{var}(\alpha) = \{x\}$, the source names as the interesting case, in the light of the earlier result, the equations $\alpha = x u_1 x u_2 \cdots u_k x$ and $\beta = \beta' v_0 x v_1 x \cdots x v_k \beta''$ with constant words $u_i, v_i$ and regular, variable-disjoint patterns $\beta', \beta''$ that do not contain $x$. Its proof first shows that minimal solutions of these equations have polynomial length, so that only polynomially many lengths of the images need to be tried. Once the length of the image of $\beta'$ is known relative to that of $\alpha$, the position of the factor $v_0 x v_1 \cdots x v_k$ against $\alpha$ is determined, and the problem reduces to how the positions of $x$ are fixed by the constant factors $v_i$; the appendix decides this, for $\beta' = y$ and $\beta'' = z$, by filling the positions (after Plandowski and Rytter) for given lengths of the images of $x$, $y$ and $z$. Finally one checks whether the variables of $\beta'$ and $\beta''$ can be assigned so that the constant factors of these patterns fit the corresponding prefix and suffix of the solution word.

A good expansion links pages for the steps this outline uses beyond the two proof prerequisites above: matching a non-cross pattern against a constant word in polynomial time; deciding, by filling the positions, whether a solution with prescribed lengths of the images exists, in time polynomial in those lengths; reducing the other equations with $\mathrm{var}(\alpha) = \{x\}$ to the interesting case, which the source only asserts; and checking whether the regular patterns $\beta'$ and $\beta''$ match a given prefix and suffix of the solution word. Each needs a source that settles it.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, "The Hardness of Solving Simple Word Equations", 42nd International Symposium on Mathematical Foundations of Computer Science (MFCS 2017), LIPIcs 83, Article 18, pp. 18:1–18:14, 2017, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Theorem 22 and the discussion following it (Section 5), and Section 1 (matching non-cross patterns, and the generalisation of one-variable equations). The proof is in the appendix of the preprint arXiv:1702.07922v2, where the theorem is numbered Theorem 11.
- Florin Manea, Dirk Nowotka and Markus L. Schmid, "On the Solvability Problem for Restricted Classes of Word Equations", Developments in Language Theory (DLT 2016), LNCS 9840, pp. 306–318, 2016, <https://doi.org/10.1007/978-3-662-53132-7_25>; read as the author preprint <http://www.mlschmid.de/preprints/conferences/2016_DLT_preprint.pdf>, Theorem 2 (one repeated variable with a non-repeated variable on each side).
