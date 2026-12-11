# Claus instances with nonempty interior tile images

In the convention of Cassaigne and Nicolas, a Claus instance is a finite alphabet $\Sigma$ containing the two distinct letters $b,e$, together with morphisms $\sigma,\tau:\Sigma^*\to\{0,1,b,e,d\}^*$. Write $L=\{d0,d1\}$ and $R=\{0d,1d\}$; the superscript $+$ allows one or more blocks and $*$ allows zero or more. The requirements are

$$
\begin{aligned}
\sigma(a)&\in L^+, & \tau(a)&\in R^+ &&(a\in\Sigma\setminus\{b,e\}),\\
\sigma(b)&\in bL^*, & \tau(b)&\in bdR^*,\\
\sigma(e)&\in L^*de, & \tau(e)&\in R^*e.
\end{aligned}
$$

The correspondence question asks whether $\sigma(w)=\tau(w)$ for some nonempty $w\in\Sigma^+$. The number of tiles is $|\Sigma|$.

## Depends on

- [The Post correspondence problem](../../../../undecidable-problems/post-correspondence-problem/pcp.md)
- [Word morphisms and concatenation](../../../syntactic-monoids/inverse-homomorphic-images-of-regular-languages/of-free-monoid-hom.md)

## Proof depends on

None.

## Sources

- J. Cassaigne and F. Nicolas, [“On the decidability of semigroup freeness”](https://doi.org/10.1051/ita/2012010), *RAIRO – Theoretical Informatics and Applications* 46 (2012), [§7.1, Definitions 7.3 and 7.7, pp. 388–389](https://www.numdam.org/item/10.1051/ita/2012010.pdf).
