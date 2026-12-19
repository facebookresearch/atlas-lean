# Joint failures imply few bad anchors

Let $A$ have density $\mu>\tau$ on $N>1$ points
in a finite vector space over $q$ elements. Fix one chart and a target polynomial per geometric
line, with at most $L$ other polynomials, all of degree at most $d$. For any $\theta>0$, the
fraction of anchors failing on at least a $\theta$ fraction of nonzero directions is at most
$[N\mu(1-\mu)/((N-1)q(\mu-\tau)^2)+Ld/q]/\theta$. Below this cutoff both agreement and
isolation hold simultaneously on more than $1-\theta$ of the directions. The factor $N/(N-1)$
pays for removing zero directions after the second moment. At $\theta=1/12$ a bracket at most
$1/24$ gives at least half good anchors. Completeness of the list then excludes every rival.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.6.3, Claim 7.59, pp. 257–258, in Theorem 7.56, pp. 255–258; the book uses agreement above $\varepsilon=c\sqrt{d/q}$ for sufficiently large $c$, yielding half the anchors and $>11/12$ good lines. Here the list bound and numerical margin are inputs; no RS algorithm or local list-corrector is constructed.
