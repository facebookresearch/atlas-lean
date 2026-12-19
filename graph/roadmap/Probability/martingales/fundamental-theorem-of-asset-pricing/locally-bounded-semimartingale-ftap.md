# The Delbaen–Schachermayer FTAP for locally bounded semimartingales

Let $S=(S^1,\ldots,S^d)$ be a locally bounded $\mathbb R^d$-valued semimartingale of discounted asset prices on a finite horizon $[0,T]$. The filtered probability space $(\Omega,\mathcal F,(\mathcal F_t)_{0\le t\le T},\mathbb P)$ satisfies the usual conditions. A predictable, vector-integrable strategy $H=(H^1,\ldots,H^d)$ is *admissible* if its gain process $G=H\mathbin\bullet S$, starting at zero, satisfies $G_t\ge-a$ for all $t\in[0,T]$ almost surely, for some constant $a\ge0$ that may depend on $H$.

Let $K=\{(H\mathbin\bullet S)_T:H\text{ is admissible}\}$ and $C=(K-L^0_+)\cap L^\infty$. The market satisfies *no free lunch with vanishing risk* (NFLVR) if

$$\overline C^{\,\lVert\cdot\rVert_\infty}\cap L^\infty_+=\{0\}.$$

Then NFLVR holds if and only if there exists a probability measure $Q\sim\mathbb P$ under which every price $S^i$ is a local martingale.

## Remarks

Each $S^i$ is a real-valued càdlàg semimartingale; jumps are allowed. Predictability refers to the predictable $\sigma$-field, and $H\mathbin\bullet S$ is the [vector stochastic integral](vector-stochastic-integral.md). The one-period finite-state counterpart is the [fundamental theorem of asset pricing for funded gains](../../../Economics/asset-pricing-and-financial-risk/part-01/fundamental-theorem-of-asset-pricing-and-state-p/funded-ftap.md).

## Depends on

- [Semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/semimartingale.md)
- [Local martingales and localization](../quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Integrability of a predictable vector process against semimartingales](vector-semimartingale-integrability.md)
- [Vector stochastic integral against semimartingales](vector-stochastic-integral.md)

## Proof sketch

Suppose NFLVR holds. The cone $C$ contains $-L^\infty_+$ and meets $L^\infty_+$ only at zero. The closedness theorem makes $C$ weak-star closed, and Kreps–Yan separation gives $Q\sim\mathbb P$ with $E_Q[X]\le0$ for every $X\in C$. Localizing the locally bounded prices and testing either sign of bounded predictable unit positions shows that each stopped $S^i$ is a $Q$-martingale, hence each $S^i$ is a $Q$-local martingale.

Conversely, under an equivalent local martingale measure, the Ansel–Stricker lemma makes every admissible gain a supermartingale starting at zero. Therefore $E_Q[X]\le0$ for every $X\in C$ and for every norm limit of elements of $C$; a nonnegative such limit vanishes $Q$-almost surely and hence $\mathbb P$-almost surely.

## Proof depends on

- [Weak-star closedness of the cone of bounded claims under NFLVR](weak-star-closedness-of-bounded-claims.md)
- [Kreps–Yan separation in $L^\infty$](kreps-yan-separation.md)
- [Lower-bounded gains from a local martingale (Ansel–Stricker)](ansel-stricker-lower-bounded-gains.md)
- [Coordinatewise integrability implies vector integrability](coordinatewise-integrability-implies-vector-integrability.md)

## Sources

- F. Delbaen and W. Schachermayer, [“A general version of the fundamental theorem of asset pricing”](https://doi.org/10.1007/BF01450498), *Mathematische Annalen* 300 (1994), 463–520.
- J. Teichmann, [*Mathematical Finance*](https://metaphor.ethz.ch/x/2019/hs/401-4889-00L/src/lecturenotesMF20180108.pdf), ETH Zürich lecture notes, Chapter 1, §5, Theorem 5.5 and Remark 5.6.
