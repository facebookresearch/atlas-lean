# The conditional mean of a Gaussian signal observed in Gaussian noise

Let $X$ and $Z$ be
independent measurable real random variables on a measure space, where $X$ is normal with
mean $m$ and variance $v \ge 0$ and $Z$ is normal with mean $0$ and variance $w > 0$, and let
$c, g \in \mathbb{R}$. The measure is then a probability measure, since the law of $X$ is.
Write $Y = c + g X + Z$. Then, almost surely,

$$E[X \mid Y] = m + \frac{g v}{g^2 v + w} \, (Y - c - g m).$$

## Sources

- derived here, as the one-dimensional case of Bayes' theorem for a linear-Gaussian observation (`MetaMathlibExt.condDistrib_linear_add_of_indepFun`).
