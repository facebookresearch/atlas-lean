# Iterated Hecke stack with level structure

**Definition (V. Lafforgue, Definition 1.2(a)).** Let $G$ be a split connected reductive group over a finite field $\mathbb F_q$, let $X$ be a smooth projective geometrically irreducible curve over $\mathbb F_q$, and let $N\subset X$ be a finite subscheme. Let $I$ be a finite set with an ordered partition $(B_1,\ldots,B_m)$. For an $\mathbb F_q$-scheme $S$, an object of the iterated Hecke stack $\operatorname{Hecke}_{N,I}^{(B_1,\ldots,B_m)}$ over $S$ consists of:

1. A leg $x_i:S\to X\setminus N$ for each $i\in I$, with graph $\Gamma_{x_i}\subset X\times S$.
2. Étale-locally trivial $G$-torsors $\mathcal P_0,\ldots,\mathcal P_m$ on $X\times S$, together with, for each $0\le j\le m$, a level structure $\psi_j:\mathcal P_j|_{N\times S}\xrightarrow{\sim}G_{N\times S}$ (an isomorphism to the trivial $G$-torsor on $N\times S$).
3. For each $1\le j\le m$, an isomorphism $\phi_j$ from $\mathcal P_{j-1}$ to $\mathcal P_j$ on the complement of $\bigcup_{i\in B_j}\Gamma_{x_i}$, satisfying $\psi_j\circ (\phi_j|_{N\times S})=\psi_{j-1}$.

## Sources

- V. Lafforgue, “Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale,” J. Amer. Math. Soc. 31 (2018), 719–891 ([DOI](https://doi.org/10.1090/jams/897)); [arXiv v10](https://arxiv.org/pdf/1209.5352v10), §1, Eq. (1.1) and Definition 1.2(a), pp. 41–42.
