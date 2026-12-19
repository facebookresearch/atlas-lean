# Coordinate formulas distinguish points of the Q¹S5 tiling model

**Lemma (Kurucz, Wolter and Zakharyaschev, Lemma 5.2, (5.17)).** Let $n,m\ge 1$ be integers, and let $\mathcal N$ be any $\mathsf{Q^1S5}$ model whose world set and individual domain are both $\{0,\ldots,nm-1\}$. At a world–individual pair $(w,d)$, assume that the unary predicate $g$ holds exactly when $w=d$, the unary predicate $x$ holds exactly when $w>0$ and $d=w-1$, and the unary predicate $o$ holds exactly when $(w,d)=(0,0)$.

Define $\theta_{0,0}=o$. For $0\le i<nm-1$, define

$$
\theta_{i+1,i+1}=g\land\exists(x\land\Diamond\theta_{i,i}).
$$

For distinct indices $i,j\in\{0,\ldots,nm-1\}$, define

$$
\theta_{i,j}=\exists\theta_{i,i}\land\Diamond\theta_{j,j}.
$$

The quantifier $\exists$ ranges over individuals at a fixed world, and $\Diamond$ ranges over worlds at a fixed individual. For all $i,j,i',j'\in\{0,\ldots,nm-1\}$,

$$
\mathcal N,i',j'\models\theta_{i,j}\quad\Longleftrightarrow\quad (i',j')=(i,j).
$$

## Depends on

- [One-variable first-order modal logics Q¹K and Q¹S5](../one-variable-first-order-modal-logics-q1k-and.md)

## Sources

- Agi Kurucz, Frank Wolter and Michael Zakharyaschev, “Deciding the existence of interpolants and definitions in first-order modal logic”, *Logical Methods in Computer Science* 21(4):6, 2025, doi:10.46298/lmcs-21(4:6)2025; [arXiv:2303.04598v4](https://arxiv.org/abs/2303.04598v4), Section 5, condition (t3) on p. 6:24 and proof of Lemma 5.2 on pp. 6:26–6:27, equations (5.13), (5.14), (5.16), and (5.17) and its accompanying recursion.
