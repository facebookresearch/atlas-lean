# Sub-exponential uniform boundary

Fix a measure $\mu$, a filtration, a real scale $c$,
a crossing level $\alpha$, and a measurable real boundary $u$. The crossing event
$\{\exists t\ge1:S_t\ge u(V_t)\}$ has real-valued measure at most $\alpha$ for all adapted
real processes $S,V$ starting at zero with $V\geq0$ and satisfying the following condition. For each
$\lambda>0$ with $c\lambda<1$, there is a nonnegative supermartingale $L$ with
$\mathbb E L_0\leq1$ and $\exp(\lambda S_t-\psi_{E,c}(\lambda)V_t)\leq L_t$ a.s. at each $t$.
Here $\psi_{E,c}(\lambda)=(-\log(1-c\lambda)-c\lambda)/c^2$ for $c\ne0$, and
$\psi_{E,0}(\lambda)=\lambda^2/2$.
The source ranges over sub-exponential pairs on arbitrary filtered probability spaces. This
predicate fixes the measure and filtration, requires a measurable boundary and nonnegative
witnesses, and tests positive tilts only. For a measure that is not finite, Lean assigns
real-valued measure zero to any set of infinite measure.

## Sources

- S. R. Howard, A. Ramdas, J. McAuliffe and J. Sekhon, *Time-uniform, nonparametric, nonasymptotic confidence sequences*, Ann. Statist. 49(2), 1055–1080 (2021), DOI 10.1214/20-AOS1991, [publisher PDF](https://projecteuclid.org/journals/annals-of-statistics/volume-49/issue-2/Time-uniform-nonparametric-nonasymptotic-confidence-sequences/10.1214/20-AOS1991.pdf), §2, Definition 1, (2.2)–(2.3), p. 1059, and Definition 2, (2.4), p. 1060, with initial mean bound one.
