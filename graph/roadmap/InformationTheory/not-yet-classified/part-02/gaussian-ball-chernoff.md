# A quadratic Chernoff tilt bounds a Gaussian small-ball probability

Let $Z$ have $d>0$ independent standard normal coordinates, and set $T=\sum_i Z_i^2$.
For a squared radius $0\lt r\le d$, the probability of $T\le r$ is at most
$\exp((d-r)/2)(\sqrt{r/d})^d$. More generally every $s\ge0$ gives the upper bound
$e^{sr}(1/\sqrt{1+2s})^d$. The left-tail choice is $s=(d/r-1)/2$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part III, Exercise III.16(a), p. 333. The exercise asks for a Chernoff estimate of a centered standard Gaussian ball. The bound in the squared-radius range $0<r\le d$, including the admissible exponential tilts, is proved here; this range is not credited to the printed display. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
