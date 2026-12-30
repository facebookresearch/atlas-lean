# Mean of a permuted product average

Let $x,y$ be two real rows of length $n\ge 0$, with $\sum_i y_i=0$. Choose $\pi$ uniformly from the $n!$ permutations of the positions. Then the [permuted product average](beta.md) has mean zero:

$$\mathbb E_\pi\left[\frac1n\sum_{i=1}^n x_i y_{\pi(i)}\right]=0.$$

The row $x$ need not be centered. The empty average is zero by convention; for $n=1$ the centering condition forces $y_1=0$.
