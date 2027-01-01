# Compatible congruences with moduli that need not be coprime

Let $R$ be a [principal ideal domain](../../factorization-domains/principal-ideal-ring.md), let $b_1,\dots,b_k\in R$ with $k\ge1$ be different from $0$, and let $r_1,\dots,r_k\in R$. There is an $x\in R$ with

$$
x\equiv r_i\pmod{b_i}\qquad\text{for all }i
$$

if and only if $r_i\equiv r_j\pmod{\gcd(b_i,b_j)}$ for all $i<j$. In this case the solutions form exactly one residue class modulo $\operatorname{lcm}(b_1,\dots,b_k)$.

For pairwise coprime moduli the condition is empty, and the statement is the Chinese remainder theorem.

## Depends on

- [Principal ideal ring and principal ideal domain](../../factorization-domains/principal-ideal-ring.md)

## Proof depends on

- [Every principal ideal domain is a unique factorization domain](../../factorization-domains/principal-ideal-domain-is-unique-factorization-domain.md), for greatest common divisors and least common multiples in terms of prime exponents

## Related results

- [Chinese remainder theorem for pairwise comaximal ideals](../ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md)

## Expansion

The proof is an induction on $k$ with the rule $\gcd(\operatorname{lcm}(b_i),b_k)=\operatorname{lcm}(\gcd(b_i,b_k))$. In Mathlib the case of two natural moduli is `Nat.chineseRemainder'`. A source check looks for the statement in the cited article.

## Sources

- O. Ore, *The general Chinese remainder theorem*, American Mathematical Monthly 59 (1952), 365–370 (not read; unverified), as background.

The proof is derived here.
