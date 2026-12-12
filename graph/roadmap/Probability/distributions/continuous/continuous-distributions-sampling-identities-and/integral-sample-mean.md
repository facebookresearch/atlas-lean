# Unbiasedness of the sample mean of identically distributed observations

Let $(\Omega, \mu)$ be a measure space and $X_0, X_1, X_2, \dots$ real random variables on it such that $X_0$ is integrable and every $X_i$ has the same distribution as $X_0$ under $\mu$ (each $X_i$ almost everywhere measurable). Then for every integer $n \ge 1$ the sample mean of the first $n$ observations has the same integral as $X_0$:

$$\int \frac{1}{n} \sum_{i=0}^{n-1} X_i \, d\mu = \int X_0 \, d\mu.$$

Neither independence nor a probability measure is assumed: identical distribution makes each $X_i$ integrable with the integral of $X_0$, and the identity follows by linearity. This is a case of the [expectation of a sample mean with a common mean](../../../laws-of-large-numbers/variance-of-the-sample-mean/integral-sample-mean.md).
