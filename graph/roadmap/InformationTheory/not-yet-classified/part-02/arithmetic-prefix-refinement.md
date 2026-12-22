# Appending a symbol refines the arithmetic-coding interval of a prefix

Let the prefixes at one depth have a probability law $P$ on a finite ordered set, and let
$q_u$ be the conditional law of the next letter on a finite ordered alphabet. Give the pairs
$(u,x)$ lexicographic order and mass $P(u)q_u(x)$. If $F(u)$ is the cumulative mass strictly
before $u$, the new left endpoint is $F(u)+P(u)\sum_{z\lt x}q_u(z)$. Its half-open interval
has width $P(u)q_u(x)$, lies inside the parent interval, and is disjoint from the other
children of that parent. All parent intervals lie in $[0,1)$; zero masses give empty intervals.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part II, Exercise II.13(a–b), p. 268, asks about cumulative endpoints and disjoint intervals for iid words. The refinement with prefix-dependent letter laws, including zero-width cells, is proved here; no dyadic encoding theorem is claimed. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
