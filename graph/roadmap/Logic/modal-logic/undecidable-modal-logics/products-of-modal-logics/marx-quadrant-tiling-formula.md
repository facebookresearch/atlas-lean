# Marx’s quadrant-tiling formula

Let $T=\{T_1,\ldots,T_k\}$ be a finite set of Wang tiles in a fixed enumeration, and take distinct propositional variables $t_1,\ldots,t_k$. Use the two-coordinate case of indexed unary modal syntax, with diamonds $\Diamond_h,\Diamond_v$ for the horizontal and vertical directions and $\Box_d\alpha=\neg\Diamond_d\neg\alpha$ for $d=h,v$. Write $E,W,N,S$ for the east, west, north and south edge colors. Marx’s formula $\varphi_T$ is the conjunction of these clauses, with the indexed clauses taken for every $i\in\{1,\ldots,k\}$:

$$
\begin{aligned}
\mathrm{AX0} &: \quad \Diamond_v\top\ \wedge\ \Diamond_h\top, \\
\mathrm{AX1} &: \quad \bigvee_{1\le i\le k} t_i, \\
\mathrm{AX2}_i &: \quad t_i\ \to\ \bigwedge_{1\le j\le k,\ j\ne i}\neg t_j, \\
\mathrm{AX3}_i &: \quad t_i\ \to\ \Box_h\bigvee_{j:\, E(T_i)=W(T_j)} t_j, \\
\mathrm{AX4}_i &: \quad t_i\ \to\ \Box_v\bigvee_{j:\, N(T_i)=S(T_j)} t_j.
\end{aligned}
$$

Here empty disjunctions and conjunctions mean $\bot$ and $\top$ respectively. In the indexed unary syntax, $\top=\neg\bot$, $\alpha\to\beta=\neg\alpha\vee\beta$, and $\alpha\wedge\beta=\neg(\neg\alpha\vee\neg\beta)$ are abbreviations.

## Depends on

- [Indexed unary modal formulas](../formula-3.md)
- [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Sources

- M. Marx, "Complexity of products of modal logics", *Journal of Logic and Computation* 9(2):197–214, 1999, doi:10.1093/logcom/9.2.197; [author's copy](https://staff.fnwi.uva.nl/m.j.marx/pub/products.pdf), §1, pp. 2–3 (the two directions and their modalities), §2, p. 6 (tiles), and §2.1, pp. 9–10 (Theorem 2.4, proof, AX 0–4).
