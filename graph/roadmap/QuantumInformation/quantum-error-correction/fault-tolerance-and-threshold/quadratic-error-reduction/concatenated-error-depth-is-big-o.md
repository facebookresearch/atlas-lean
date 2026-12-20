# Growth of the sufficient concatenation depth

Fix real numbers $c>0$ and $p$ with $0<cp<1$. For a real target $\varepsilon$ with
$0<c\varepsilon<1$, round the [depth bound](concatenated-error-le-of-depth.md) up to
the least nonnegative integer above or equal to it:

$$
K(\varepsilon)=\max\left\{0,\left\lceil\log_2\!\left(\frac{\log(c\varepsilon)}{\log(cp)}\right)\right\rceil\right\}.
$$

Then $K(\varepsilon)=O(\log\log(1/\varepsilon))$ as $\varepsilon\to 0$ from above.
Here $\log$ denotes the natural logarithm.
