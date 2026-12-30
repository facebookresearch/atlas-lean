# Moments from generating functions and Laplace–Stieltjes transforms

For a nonnegative integer-valued random variable $X$ with generating function $P_X(z) = E[z^X]$, the $k$-th derivative $P_X^{(k)}$ exists on $(0, 1)$ for every $k$ and tends, as $z \to 1$ from the left, to the factorial moment $E[X(X - 1)\cdots(X - k + 1)]$, which may be infinite. For a nonnegative random variable $X$ with Laplace–Stieltjes transform $\tilde X(s) = E[e^{-sX}]$, the $k$-th derivative $\tilde X^{(k)}$ exists on $(0, \infty)$ for every $k$, and $(-1)^k \tilde X^{(k)}(s)$ tends, as $s \to 0$ from the right, to $E[X^k]$, which may be infinite. If the law of $X$ is the mixture that equals one law with probability $q$ and another with probability $1 - q$, then for $|z| \le 1$ its generating function is $q$ times the generating function under the first law plus $1 - q$ times the one under the second.

## Remarks

The source's claims beyond the statement above. Adan and Resing (Sections 2.2 and 2.3) also state that $P_X(1) = 1$ and $P_X(0) = P(X = 0)$, that $\tilde X(0) = 1$, that for independent $X$ and $Y$ the generating function and the Laplace–Stieltjes transform of $X + Y$ are the products of those of $X$ and $Y$, and that the Laplace–Stieltjes transform of a mixture is the same mixture of the transforms. The statements on generating functions are on the pages linked under Depends on.

## Depends on

- [The generating function at 0](../../characteristic-functions/probability-generating-functions/pgf-zero.md)
- [The generating function at 1](../../characteristic-functions/probability-generating-functions/pgf-one.md)
- [Generating function of a sum of independent variables](../../characteristic-functions/probability-generating-functions/pgf-add-of-indep-fun.md)

## Sources

- I. Adan and J. Resing, *Queueing Systems*, lecture notes, Eindhoven University of Technology, <https://www.win.tue.nl/~iadan/queueing.pdf>, Sections 2.2 and 2.3.
