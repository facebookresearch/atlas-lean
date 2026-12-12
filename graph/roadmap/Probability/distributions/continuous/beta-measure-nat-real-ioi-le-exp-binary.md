# Upper tail of an integer-shape Beta posterior

Let $s,f$ be nonnegative integers and
put $m=s+f+1$. For $0\lt x\lt y<1$ and $s\le mx$, the probability that a
$\mathrm{Beta}(s+1,f+1)$ draw is strictly above $y$ is at most $\exp[-m d(x,y)]$,
where $d(x,y)=x\log(x/y)+(1-x)\log((1-x)/(1-y))$ is Bernoulli relative entropy in nats.

## Sources

- S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, doi:10.1145/3088510. In the [corrected author copy](http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf), see p. A:11, proof of Lemma 2.12 after (6), and p. A:23, Facts 1 and 3.
