# Horizon threshold for a Beta upper tail

Suppose an arm has $s$ successes and $f$
failures, with $m=s+f+1$. Let $0\lt x\lt y<1$, assume $s\le mx$, and fix a positive horizon $T$.
Once $m d(x,y)\ge\log T$, a $\mathrm{Beta}(s+1,f+1)$ draw exceeds $y$ with probability at
most $1/T$, where $d(x,y)=x\log(x/y)+(1-x)\log((1-x)/(1-y))$ in nats.

## Sources

- S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, doi:10.1145/3088510. In the [corrected author copy](http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf), see p. A:11, proof of Lemma 2.12 after (6), and p. A:23, Facts 1 and 3. The source applies the bound to arms played more than $L(T)=\log T/d(x,y)$ times; the weaker condition $m d(x,y)\ge\log T$ here comes from its displayed inequality chain.
