# Reciprocal bound for the final amicable congruence class

Let $\mathcal R$ be the residual class of unordered amicable pairs. Then

$$
\sum_{U\in\mathcal R}w(U)<9.879.
$$

In this class both members exceed $e^{749}$ in the even case, with at least one above $e^{750}$, and both exceed $e^{1499}$ in the odd case, with at least one above $e^{1500}$. These lower cutoffs apply to either choice of representative, including when only one member lies above the larger cutoff.

## Depends on

- [Amicable pairs and their members](amicable-pair-data.md), for the pair weight and divisor sums.
- [Exceptional and residual classes of amicable pairs](amicable-proof-classes.md), for $\mathcal R$ and its factor restrictions.

## Proof depends on

- The pair-weight multipliers of §3.2 and the odd-prime product bound (3.4). They allow the reciprocal of the representative to pay for both members.
- The divisor-sum witness and the prime congruence of §5. The relevant arithmetic inputs are the logarithmic harmonic sums of Lemma 2.4, the inverse-square prime tail of Lemma 2.7, and the progression reciprocal bound of Lemma 2.8.
- The three numerical interval sums at the end of §5: the even intervals starting at $k=750$, the odd intervals $1500\le k\le5000$, and the odd intervals $k>5000$.

## Proof outline

For either member $u$ of a residual pair, the bound $\omega(u)\le4\log\log u$ forces some prime-power component of $u$ to be at least $u^{1/(4\log\log u)}>31L(u)$. Exclusion of $\mathcal E_2$ prevents a component this large from being a proper prime power, and also gives $P(u)^2\nmid u$. The two largest prime factors are different: a common largest prime would violate the $A_4$ condition. Orient the pair as $n=pm$, $n'=p'm'$ with $p=P(n)>p'=P(n')$, not necessarily with $n>n'$. Put $k=\lceil\log n\rceil$ and $L_k=\exp(\sqrt{k}/5)$.

Since $n\notin A_7$, the prime $r=P(\sigma(m))$ exceeds $100L_k$. From $r\mid\sigma(m)$ and $\sigma(n)=\sigma(n')$, multiplicativity gives prime-power components of $m$ and of $n'$ whose divisor sums are divisible by $r$. Each such component exceeds $r/2$. Both are first powers: they exceed $15L(n)$ and $15L(n')$, respectively, so the proper-prime-power exclusion applies to both. For the comparison, the pair ratios give $n'\le k^2n$: in the even case use the divisor $u/2$ of the larger member $u$, and in the odd case use $\sigma(n)/n\le(3/2)^{\omega(n)}\le(3/2)^{4\log k}<k^2$. Hence $L(n')/L(n)\le\exp((2\log k+1)/(10\sqrt{k}))<2$ for $k\ge750$.

Write the resulting primes as $q$ and $q'$ respectively. Then $q\mid m$, $q'\mid n'$, and $q\equiv q'\equiv-1\pmod r$. In particular $q'>r$, since $r-1$ is even and greater than $2$. If $q'$ divided $n$, it would violate the $A_4$ exclusion for $n$. Now $n'=p s(m)+\sigma(m)$, so

$$
p s(m)+\sigma(m)\equiv0\pmod{q'}.
$$

If $q'\mid\sigma(m)$, this congruence and $p>p'\ge q'$ would imply $q'\mid s(m)$ and then $q'\mid m$, a contradiction. Thus both $\sigma(m)$ and $s(m)$ are nonzero modulo $q'$, and for fixed $m,q'$ this puts $p$ in one reduced residue class modulo $q'$, with $p>q'$. Writing $m=qm_1$, the progression estimate bounds the inner prime sum over $p$, the logarithmic harmonic estimate bounds the sum over positive integers $m_1$, and the two progressions $-1$ modulo $r$ leave an inverse-square tail over primes $r>100L_k$. For even pairs the $m_1$ sum uses $3\nmid n$.

The multiplier for $1/n$ is $3$ for evens and $2.5$ for odds with $k\le5000$. For larger odd $k$, use $1.3\log(1+4\log k)$ from (3.4). Indeed the exact pair weight is $h(n')/n$; when $n'\le n$ the odd-prime product uses $\omega(n')\le4\log k$, while when $n'>n$ the weight is already less than $2/n$. Applying these multipliers in the three interval ranges of §5 gives contributions less than $8.3484$, $1.5215$, and $0.0082$ for even pairs, lower-range odd pairs, and higher-range odd pairs respectively. Their sum is $9.8781<9.879$.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of Computation 88 (2019), 1503–1526, Lemmas 2.4, 2.7–2.8 (pp. 1505–1507), (3.4) and §3.2 (pp. 1510–1511), and §5, from the divisor-sum witnesses to the final three estimates (pp. 1523–1525): <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
