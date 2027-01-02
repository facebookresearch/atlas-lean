# Reciprocal bound for the earlier amicable cases

Let $\mathcal P$ be the family of unordered amicable pairs and $\mathcal R$ its residual class. Then

$$
\sum_{U\in\mathcal P\setminus\mathcal R}w(U)<204.267.
$$

## Depends on

- [Amicable pairs and their members](amicable-pair-data.md), for $\mathcal P$ and $w$.
- [Exceptional and residual classes of amicable pairs](amicable-proof-classes.md), for $A_0,\ldots,A_7$, $\mathcal E_2$, and $\mathcal R$.

## Proof depends on

- The finite enumeration through $10^{14}$, the square and twice-square estimates, and the prime reciprocal estimate of Lemma 2.6 used in Proposition 3.1. In the even-even case, use Lee's divisibility result as quoted in Remark 3.1: neither member is divisible by $3$. Corollary 3.1 supplies the later restrictions modulo $4$ and on divisibility by $28$.
- The coprime harmonic estimates of Corollary 2.1 and Lemmas 2.2–2.3, the ordered-factorization estimate of Lemma 2.5, the multipliers of §3.2 and (3.4), and the prime estimates in Lemmas 2.6–2.8. These support Propositions 3.2–3.4 and 4.1–4.3, along with the cofactor uniqueness used in Propositions 3.4 and 4.2 and the cofactor congruence used in Proposition 4.3.
- The odd abundancy moments in Proposition 3.5, and the even congruence and abundancy estimates leading from Proposition 3.6 to (3.14).
- The smooth reciprocal estimates in Lemma 2.9, Remark 2.1, and the [Nguyen–Pomerance bound for reciprocal sums of smooth numbers](../../../primes-primality/primality-tests-pseudoprimes/pseudoprimes-and-carmichael-numbers/even-pseudoprimes/smooth-reciprocal-tail-lt-nguyen-pomeran.md) (Lemma 2.10), used in Proposition 4.4.

## Proof outline

The estimates charge either individual members or whole pairs. Overlap is harmless because all terms are nonnegative. The budgets are:

- $2.826$ for the members of $A_0$ (Proposition 3.1).
- $0.029$ for pairs meeting $A_1$ with a member above $e^{100}$ (Proposition 3.2).
- $4.500$ for $\mathcal E_2$. The proof of Proposition 3.3 already sums the proper-prime-power estimates over integer interval indices $k$ starting at $750$ for evens and $1500$ for odds, where $e^{k-1}<n<e^k$. These intervals include the padded portions of $\mathcal E_2$. The bounds are $2.6906$ and $1.1306$ for those two tests and less than $0.6781+10^{-29}$ for the repeated-largest-prime test. The odd cutoff on $h$ permits the multiplier $2.5$ in the intervals up to $e^{5000}$.
- $0.349$ for pairs in $A_3$ with a member above $e^{300}$ (Proposition 3.4; membership in $A_3$ is symmetric).
- $35.849$ for the odd pair charge described below, using the moments of Proposition 3.5, with the budget of (3.12).
- $143.736$ for the individual even members $n$ with $10^{14}<n<e^{750}$, by (3.14).
- $0.049$, $3.469$, $2.061$, and $11.399$ for pairs meeting $A_4$, $A_5$, $A_6$, and $A_7$, respectively, with a member above $e^{750}$ if even or $e^{1500}$ if odd (Propositions 4.1–4.4).

**Odd pair charge.** For an odd pair $\{a,b\}$ with $a<b$, charge the whole pair if $a<e^{1500}$, or if $e^{1500}\le a<e^{5000}$ and $h(a)>2.5$. Since $h(a)=1+b/a>2$ and $w(\{a,b\})<2/a$, the first charge is bounded by $0.023773(1500+1.28)$, using the $j=18$ moment in the proof of Proposition 3.5. For the second charge, use the $j=44$ moment. For real $0<A<B$, the reciprocal sum of positive odd integers in $[A,B)$ is at most $1+\tfrac12\log(B/A)$: keep the first term and bound the rest by integration over intervals of length two. In the divisor convolution (3.10), the corresponding interval for the complementary odd factor, for each positive odd divisor $d$, is $[e^{1500}/d,e^{5000}/d)$. Its ratio of endpoints is $e^{3500}$. Inserting this bound in the moment calculation (3.9)–(3.11) bounds the second charge by $3.777\cdot10^{-5}(3500+2)$. The two charges total less than $35.849$. This use of the moments, rather than the memberwise inequality (3.12) alone, also pays for a partner above $e^{5000}$ when the smaller member has $h(a)>2.5$ below that cutoff.

**Coverage.** Opposite-parity pairs are counted entirely in $A_0$. For a same-parity pair with neither member above its respective cutoff $e^{750}$ or $e^{1500}$, use $A_0$ and (3.14) memberwise in the even case, and the odd pair charge in the odd case. The endpoint $10^{14}$, if amicable, lies in the opposite-parity case: $\sigma(10^{14})=\sigma(2^{14})\sigma(5^{14})$ is odd. Positive integral powers of $e$ are not integers, so the exponential endpoints add no terms.

Now let the larger member exceed its parity cutoff. Neither member can be in the size cases of $A_0$: if $u<e^{300}$, its partner satisfies $s(u)<u^2<e^{600}$. After the odd pair charge is removed, membership of either member in $A_1$, $A_2$, or $A_3$ is paid for by Proposition 3.2, the $\mathcal E_2$ charge, or Proposition 3.4, respectively. Any pair meeting $\mathcal E_2$ or one of $A_4,\ldots,A_7$ is also paid for. An even pair that remains has $3\nmid ab$ by Remark 3.1. Its smaller member satisfies $a=s(b)>b/2>e^{749}$, since $1$ and $b/2$ are distinct proper divisors of $b$. In the odd case, if a pair straddles $e^{1500}$ and satisfies $h(a)\le2.5$, then $a\ge b/1.5>e^{1499}$; if it fails the ratio condition, the odd pair charge already covers it. Thus straddling pairs that are not paid for by an earlier estimate are in $\mathcal R$, not left with an unpaid larger member outside $\mathcal R$. The listed budgets sum to $204.267$, with strict bounds among the contributions.

## Sources

- Hanh My Nguyen and Carl Pomerance, *The reciprocal sum of the amicable numbers*, Mathematics of Computation 88 (2019), 1503–1526, §2 (pp. 1504–1508), Propositions 3.1–3.6, Remark 3.1, Corollary 3.1, and (3.12), (3.14) (pp. 1509–1516), Propositions 4.1–4.4 (pp. 1516–1523), and the earlier-case total in §5 (p. 1525): <https://math.dartmouth.edu/~carlp/mcom3362.pdf>.
