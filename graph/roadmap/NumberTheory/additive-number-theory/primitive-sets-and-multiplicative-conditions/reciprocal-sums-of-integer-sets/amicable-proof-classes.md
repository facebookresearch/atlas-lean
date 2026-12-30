# Exceptional and residual classes of amicable pairs

For a positive integer $u$, let $P(u)$ be its largest prime factor, with $P(1)=0$, and let $\omega(u)$ count its distinct prime factors. For real $x\ge1$, put $L(x)=\exp(\sqrt{\lceil\log x\rceil}/5)$, where $\log$ is natural. A proper prime power means $q^j$ with $q$ prime and integer $j\ge2$. For an amicable number $n$ and its partner $n'=s(n)$, write $p=P(n)$, $p'=P(n')$, $m=n/p$, and $m'=n'/p'$. These cofactors are positive integers.

## Exceptional sets of members

The sets $A_0,\ldots,A_7$ consist of amicable numbers and are defined in order:

- $A_0$: $n<10^{14}$, or the pair has opposite parity, or $10^{14}<n<e^{300}$ and $4\nmid\sigma(n)$.
- $A_1$: $n\notin A_0$ and $\omega(n)>4\log\log n$.
- $A_2$: $n\notin A_0\cup A_1$ and at least one of these conditions holds: (i) $n$ is even, $n>e^{750}$, and a proper prime power greater than $15L(n)$ divides $n$; (ii) $n$ is odd, $n>e^{1500}$, a proper prime power greater than $15L(n)$ divides $n$, and $h(n)\le2.5$ if $n<e^{5000}$; (iii) $n>e^{300}$ and $P(n)^2\mid n$.

For $j=3,4,5,6,7$, membership in $A_j$ requires that neither $n$ nor $n'$ belong to any $A_i$ with $0\le i<j$, and imposes the following additional condition:

- $A_3$: $4\nmid\sigma(n)$.
- $A_4$: a prime greater than $31L(n)$ divides $\gcd(n,n')$.
- $A_5$: $mm'\le n/(10L(n))$.
- $A_6$: $p>n^{3/4}L(n)$.
- $A_7$: $P(\sigma(m))\le100L(n)$.

## Pair classes used at the cutoffs

Write each pair in $\mathcal P$ as $\{a,b\}$ with $a<b$. Let $\mathcal E_2$ consist of the same-parity pairs neither of whose members is in $A_0\cup A_1$, subject to the following two conditions:

1. If the pair is odd and $a<e^{5000}$, then $h(a)\le2.5$.
2. At least one member $u$ satisfies one of the following: $u>e^{300}$ and $P(u)^2\mid u$; $u$ is even, $u>e^{749}$, and a proper prime power greater than $15L(u)$ divides $u$; or $u$ is odd, $u>e^{1499}$, and a proper prime power greater than $15L(u)$ divides $u$.

The residual class $\mathcal R$ consists of pairs not in $\mathcal E_2$ with neither member in $A_0\cup\cdots\cup A_7$, satisfying one of the following:

- Both members are even, $3\nmid ab$, $a>e^{749}$, and $b>e^{750}$.
- Both members are odd, $a>e^{1499}$, and $b>e^{1500}$; if $a<e^{5000}$, also $h(a)\le2.5$.

For $a<b$, one has $h(b)=1+a/b<2$. Thus the odd-pair condition on $h(a)$ bounds both ratios. The lower cutoffs for $a$ and for the proper-prime-power filter include the first full logarithmic intervals used in the estimates. They do not redefine the published sets $A_j$.

## Depends on

- [Amicable pairs and their members](amicable-pair-data.md), including $\sigma$, $h$, and the partner convention.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of Computation 88 (2019), 1503–1526, Proposition 3.1 and Remark 3.1 (p. 1509), Propositions 3.2–3.4 (pp. 1510–1513), Propositions 4.1–4.4 (pp. 1516–1523), and the logarithmic summation ranges of §5 (pp. 1523–1525): <https://math.dartmouth.edu/~carlp/mcom3362.pdf>. The pair classes above make the cutoff conventions in the estimates explicit.
