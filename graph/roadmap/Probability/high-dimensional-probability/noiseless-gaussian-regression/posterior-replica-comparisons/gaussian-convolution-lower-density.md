# Gaussian-convolution lower density for a Gaussian label map

For natural $d,k$, an array $A$ of $k$ rows in $\mathbb R^d$, a measure $\nu$ on $\mathbb R^d$ and $y\in\mathbb R^k$, put $r_n=1/(n+1)$ for $n=0,1,\dots$. Define

$$
D_{\mathrm{gauss}}(A,y)=\liminf_{n\to\infty}\int
 (2\pi r_n^2)^{-k/2}\exp\!\left(-\frac{\|Ax-y\|_2^2}{2r_n^2}\right)\,d\nu(x).
$$

This is a nonnegative lower integral followed by the extended-nonnegative limit inferior, not a real limit defaulting to zero. The smoothing standard deviation in each coordinate is $r_n$.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)

## Proof depends on

None.

## Sources

- [Pinned Euclidean norm and Gaussian-convolution formula](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/PosteriorReplicas.lean#L215-L228)
