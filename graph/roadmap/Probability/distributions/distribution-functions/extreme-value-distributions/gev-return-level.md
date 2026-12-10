# Computing a return level from a GEV block model

Let a block maximum have the GEV CDF $B(x)=G_\xi((x-\mu)/\sigma)$ with $\mu,\xi\in\mathbb R$, $\sigma>0$. For a real return period $T>1$ (in blocks), put $q=1-1/T$ and $w=-\log q$. The unique real $r_T$ satisfying $\Pr(M>r_T)=1/T$ is

$$
r_T=\begin{cases}
\mu+\sigma(w^{-\xi}-1)/\xi,&\xi\ne0,\\
\mu-\sigma\log w,&\xi=0.
\end{cases}
$$

## Inversion and boundary check

Here $0<q<1$ and $w>0$. For nonzero shape, $1+\xi(r_T-\mu)/\sigma=w^{-\xi}>0$, so substitution in the interior GEV formula gives $B(r_T)=e^{-w}=q$. For zero shape use the Gumbel inverse. The CDF increases strictly where its values lie between zero and one; outside that interval of support it cannot take the value $q$. This proves uniqueness even for a finite upper endpoint. As a check, $\mu=0$, $\sigma=1$, $\xi=-1$ gives $r_T=1+\log(1-1/T)<1$.

This calculation assumes the block law itself is GEV. For a fitted block law it gives a model return level, not an exact frequency for future data. Without continuity a generalized inverse may land on an atom: for a block maximum equal to zero almost surely, its $0.9$-quantile is zero but the strict exceedance probability there is zero, not $0.1$.

## Depends on

- [GEV shape and support](gev-types.md)

## Proof depends on

- [GEV shape and support](gev-types.md)
- [Gumbel CDF inverts the quantile](../../continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf-gumbel-quantile.md)

## Sources

- [QRM Tutorial, *Extreme value theory*, §5.1.4, “Return levels and return periods”](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=18)
- [QRM Tutorial, *Extreme value theory*, Definition 5.2 (GEV location, scale and shape)](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=5)
