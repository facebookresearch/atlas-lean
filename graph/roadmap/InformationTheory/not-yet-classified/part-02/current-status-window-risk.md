# A one-sided inspection window estimates the event-time CDF at the midpoint

Let the event time have a probability law dominated by twice Lebesgue measure.
Independently inspect it at a uniform time on $[0,1]$, and repeat independently
$n>0$ times. Put $h=1/(2n^{1/3})$. Count the inspections in $(1/2,1/2+h]$
at which the event has already occurred, and divide by $nh$. The resulting
estimator of the event-time CDF at $1/2$ has mean squared error at most $3n^{-2/3}$.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part VI, Exercise VI.17, p. 668, asks for a two-sided minimax rate under lower and upper density bounds. The proposed estimator, explicit constant and finite-sample upper bound using the density ceiling alone are proved here; no lower bound is asserted. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
