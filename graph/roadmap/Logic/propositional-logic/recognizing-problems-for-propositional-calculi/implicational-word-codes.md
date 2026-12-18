# Implicational codes of nonempty words

Fix a finite alphabet $\mathcal{A}=\{a_1,\ldots,a_m\}$ of distinct letters indexed by $1,\ldots,m$, where $m\ge 1$. Fix a propositional variable $p$ and a formula $\widehat{p}$ built using only $p$ and implication. For any formula $U$, write $\widehat{U}$ for the result of replacing every occurrence of $p$ in $\widehat{p}$ by $U$. For formulas $U,V$, put

$$
U\circ V=((\widehat{V}\to\widehat{V})\to\widehat{V})\to\bigl(\widehat{U}\to((\widehat{V}\to\widehat{V})\to\widehat{V})\bigr),
\qquad U\cdot V=((U\to U)\to U)\circ V.
$$

Set $D_0=p$ and $D_{i+1}=p\to D_i$ for $0\le i<m$. For $1\le i\le m$, the letter $a_i$ has code $D_i\circ p$. For a word $w=a_{i_1}\cdots a_{i_n}$ with $n\ge 1$ and $1\le i_j\le m$ for $1\le j\le n$, its code $\mathcal{C}(w)$ is the finite set of formulas obtained by combining the corresponding letter codes in order with $\cdot$, using every full binary parenthesization. For $n=1$, this is the singleton containing the code of the sole letter.

## Depends on

- [Propositional calculi with modus ponens and substitution](propositional-calculi-with-modus-ponens-and.md)

## Proof depends on

None.

## Sources

- Grigoriy V. Bokov, "Undecidable problems for propositional calculi with implication", Logic Journal of the IGPL 24(5):792–806 (2016), doi:10.1093/jigpal/jzw013; arXiv:1502.00978v1, Section 3.4, equation (1), Definition 3.5, and the definition of a word code on p. 10; pp. 8–10.
