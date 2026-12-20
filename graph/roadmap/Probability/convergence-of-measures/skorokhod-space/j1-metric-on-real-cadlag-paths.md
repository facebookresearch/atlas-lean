# The $J_1$ distance is a metric on real càdlàg paths

Let $T>0$ and let $d$ be the real-valued $J_1$ distance on $D[0,T]$. Then $d$ is a metric. For all $f,g,h\in D[0,T]$ it satisfies

$$
\begin{aligned}
&0\le d(f,g),\qquad d(f,g)=d(g,f),\\
&d(f,h)\le d(f,g)+d(g,h),\\
&d(f,g)=0\quad\Longleftrightarrow\quad f(t)=g(t)\text{ for every }t\in[0,T].
\end{aligned}
$$

## Depends on

- [The real-valued $J_1$ distance between real paths](real-j1-distance.md)

## Proof depends on

- [The extended $J_1$ distance from a path to itself is zero](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist-self.md)
- [Symmetry of the extended $J_1$ distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist-comm.md)
- [The triangle inequality for the extended $J_1$ distance](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-edist-triangle.md)
- [Skorokhod paths are right-continuous with left limits](../../central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/is-cadlag.md)
- [A real càdlàg path has at most countably many discontinuities](countable-discontinuities-of-cadlag-paths.md)
- [Time changes fix the terminal time](time-changes-on-a-compact-interval.md)

## Sources

- J. V. Deshmukh, R. Majumdar and V. S. Prabhu, [“Quantifying conformance using the Skorokhod metric”](https://doi.org/10.1007/s10703-016-0261-8), *Formal Methods in System Design* (2017), §2.2, Definition 1, equation (1) (the distance with both trace domains equal to $[0,T]$).
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), §12, “The Skorohod Topology”; see also the 1st ed. (1968), §14, pp. 111–112, for the metric axioms on the unit interval.
