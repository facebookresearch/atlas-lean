# Computing a return level from a GEV block model

Let a block maximum have law $P$ with
GEV location $\mu$, scale $\sigma>0$ and shape $\xi$. For a real period $T>1$, write
$w=-\log(1-1/T)$. Exactly one level $x$ has strict exceedance probability $P((x,\infty))=1/T$:
it is $\mu-\sigma\log w$ for $\xi=0$ and $\mu+\sigma(w^{-\xi}-1)/\xi$ otherwise.

## Sources

- E. Gilleland and R. W. Katz, *extRemes 2.0: An Extreme Value Analysis Package in R*, [equations (2)–(4), pp. 3–4](https://www.jstatsoft.org/article/view/v072i08/v72i08.pdf#page=3), state the GEV return level using the reciprocal of $w$. Uniqueness from the interior CDF formula alone is not stated there and is proved here.
