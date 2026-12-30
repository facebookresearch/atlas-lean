# Conditional law of the exposed-case count

In a stratum of $T\ge 2$ people, let the exposed set $E$ have any distribution on subsets of
fixed size $M$, where $0\le M\le T$. Given $E=e$, let disease indicators be independent with
probabilities $p_e$ on $e$ and $q_e$ off $e$. For each $e$ of positive probability assume
$0<p_e,q_e<1$ and the same odds ratio $\psi=p_e(1-q_e)/(q_e(1-p_e))$.
Write $A,B$ for the exposed and unexposed case counts, $C=M-A$ and $D=T-M-B$.

Condition on $A+B=N$ for any integer $0\le N\le T$. Under this conditioning $A$ is independent
of $E$ and has the extended hypergeometric law with parameters $T,M,N,\log\psi$. Explicitly,
for $a\in I=[\max(0,N+M-T),\min(N,M)]\cap\mathbb Z$ the conditional mass is

$$\Pr(A=a\mid A+B=N)=
\frac{h(T,M,N,a)\,\psi^a}{\sum_{j\in I}h(T,M,N,j)\,\psi^j},$$

where $h$ is the hypergeometric mass function. Outside $I$ the mass is zero.
For $\psi=1$ this is the hypergeometric law with population $T$, marked count $M$ and sample size $N$.
The formula includes deterministic exposure sets, zero margins and one-point supports.

## Depends on

- [Hypergeometric mass function](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/hypergeometric-real.md)
- [Hypergeometric distribution](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/hypergeometric.md)
- [Extended hypergeometric distribution](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/extended-hypergeometric/ext-hypergeom.md)

## Proof depends on

- [Normalization of the hypergeometric mass function](../../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/sum-hypergeometric-real.md)

## Expansion

Separate the counting law at fixed exposure set, conditional independence under mixing and the null specialization.

## Sources

The linked mass functions specify the distribution conventions. The conditional law and independence are derived here.
For the uniform exposure-set model with constant probabilities, see the [co-occurrence law](../../../../Biology/bioinformatics/networks-gene-sets-and-microbial-communities/cooccurrence-affinity/urn-conditional-law.md).
