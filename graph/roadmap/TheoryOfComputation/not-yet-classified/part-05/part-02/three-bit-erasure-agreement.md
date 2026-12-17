# Three-bit majority outperforms a single coordinate under heavy erasure

One party sees three independent fair bits. The other sees each bit independently with
retention probability $p\in[0,1]$, with an erasure symbol otherwise. Without exchanging
messages they try to agree. If the first party outputs majority, the best agreement
probability is $1/2+3p/4-3p^2/4+p^3/2$, attained by majority of the visible bits (ties
false). If the first party uses coordinate zero, the best is $(1+p)/2$, attained by using
the visible bit and defaulting to false on erasure. Both first-party outputs are unbiased,
and the majority strategy strictly improves on the coordinate for $0\lt p<1/2$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 2.56(c–d), pp. 66–67, poses optimization and non-dictatorship questions for erasure observations. The optimal decoder values for the two specified three-bit encoders, their exact polynomials and their finite comparison are proved here.
