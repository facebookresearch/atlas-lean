# Strongly independent systems are linearly bounded

The size of a strongly independent system is linearly bounded by two of its equations, with sharper bounds when the system has a common linear-rank-$(n-1)$ solution.

Let $T=\{E_1,\dots,E_m\}$ be a strongly independent system in $n$ unknowns, with $m\ge2$, and write $E_i=(u_i,v_i)$, $|E_i|=|u_iv_i|$ and $|E_i|_x=|u_iv_i|_x$. For $k<\ell$, put

$$
t_{k\ell}^{E_1,E_2}=S_{E_1,x_k}S_{E_2,x_\ell}-S_{E_2,x_k}S_{E_1,x_\ell}.
$$

Then

1. $m\le|E_1|+|E_2|+2$;
2. for every $k<\ell$ with $t_{k\ell}^{E_1,E_2}\ne0$,
   $m\le2(|E_1|_{x_k}+|E_1|_{x_\ell})+2$.

At least one such nonzero minor exists. If $T$ has a common solution of rank $n-1$, the bounds improve to

$$
m\le|E_1|+|E_2|+1
$$

and, for every $k<\ell$ with $t_{k\ell}^{E_1,E_2}\ne0$,

$$
m\le2(|E_1|_{x_k}+|E_1|_{x_\ell})+1.
$$

For $m\ge3$, witnesses for deleting $E_3,\dots,E_m$ give $m-2$ pairwise linearly nonequivalent common rank-$(n-1)$ solutions of $E_1,E_2$. A common rank-$(n-1)$ solution of the whole system gives one additional class.

## Depends on

- [Linear rank of a word morphism](linear-rank-of-word-morphisms.md)
- [Polynomial data of a word equation](word-equation-polynomial-data.md)
- [Strongly independent systems of word equations](strongly-independent-systems-of-word-equations.md)

## Proof depends on

- [Common rank-n-minus-one solutions of strongly independent equations are bounded](common-rank-n-minus-one-solutions-are-bounded.md)
- [Distinguishing rank-n-minus-one solutions are linearly nonequivalent](distinguishing-solutions-are-linearly-nonequivalent.md)

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Theorem 21 and Lemma 20
