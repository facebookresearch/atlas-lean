# A basic Nielsen component reduces to its jumbled projection

Let $E$ be a basic regular word equation $\alpha=\beta$, put $Y=\operatorname{var}(E)\setminus\Delta(E)$ and $E_Y=(\pi_Y(\alpha)=\pi_Y(\beta))$, and define

$$
d=\max\{1,\operatorname{diam}(G^{\Rightarrow}_{[E_Y]})\}.
$$

Then

$$
\operatorname{diam}(G^{\Rightarrow}_{[E]})\in O(d\,|E|^2),
$$

with a constant independent of $E$.

## Depends on

- [Basic quadratic word equations](basic-word-equations.md)
- [Jumbled basic regular equations](jumbled-basic-regular-equations.md)
- [Nielsen transformations of quadratic word equations](nielsen-transformations.md)
- [The Nielsen invariant of a basic regular equation](nielsen-invariant-of-basic-regular-equations.md)

## Proof depends on

- [Isolated path compressions of directed graphs](isolated-path-compressions.md)
- [Projecting diagonal-invariant variables gives a jumbled equation](projecting-diagonal-invariant-variables-gives-jumbled-equations.md)

## Expansion

The proof of Theorem 6.8 is a section-long structural analysis. It needs Definitions 6.4–6.6 (the morphisms $\Phi_E$, the sets $V_\varphi^E,U_\varphi^E,H_\varphi^E$, and closeness), Lemma 6.7, Fact 6.9 and Lemmas 6.10–6.18. In the final chain, Lemmas 6.15–6.16 prove the copy-and-compression statement, Lemma 6.17 proves that the subgraphs $H_\varphi^E$ cover the component, and Lemma 6.18 derives the quadratic diameter factor. These ingredients need pages before this result is ready to prove.

## Sources

- Joel D. Day and Florin Manea, "On the structure of solution-sets to regular word equations", *Theory of Computing Systems* 68 (2024), 662–739, <https://doi.org/10.1007/s00224-021-10058-5>, Theorem 6.8, especially statement 3.
