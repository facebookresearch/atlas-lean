# List–Pettit impossibility in valuation form

In the valuation model with two truth values ($t = 2$, so $\neg$ and $\wedge$ are classical), let the agenda $Y$ contain $p$, $q$, $p \wedge q$ and $\neg(p \wedge q)$ for two distinct atomic propositions $p, q$, and let there be $n \ge 2$ individuals. Then no aggregation function $A : V^N \to V$ is both anonymous and systematic.

## Remarks

This is Pauly and van Hees's restatement of the List–Pettit theorem in their valuation framework, where collective judgements are valuations and hence automatically complete and consistent. Their printed statement does not repeat the hypothesis $n \ge 2$ of List and Pettit, and it is needed: with one individual, the rule $A(v) = v$ is anonymous and systematic.

## Depends on

- [Valuation aggregation in Post's many-valued logic](valuation-aggregation-model.md)

## Proof depends on

None beyond the statement prerequisites.

## Expansion

*(derived, not stated in the source)*

Systematicity gives one decision method $D : \{0,1\}^N \to \{0,1\}$ for all of $Y$, and since the values of the atom $p$ can be chosen freely, anonymity makes $D(x)$ depend only on the number of $i$ with $x_i = 1$. Take the profile in which individual $1$ accepts $p$ and $q$, individual $2$ only $p$, individual $3$ (if $n \ge 3$) only $q$, further even-numbered individuals both and further odd-numbered individuals neither. If $n$ is even, $p \wedge q$ and $\neg(p \wedge q)$ each have $n/2$ supporters, so they get the same collective value, which no valuation allows. If $n$ is odd, $p$, $q$ and $\neg(p \wedge q)$ each have $(n+1)/2$ supporters and get a common value $d$, but a valuation gives $p \wedge q$ the value $\min(d, d) = d$ and $\neg(p \wedge q)$ the value $1 - d$. This is the List–Pettit appendix argument transcribed into valuations. In the profile used, for even $n \ge 2$ the propositions $p \wedge q$ and $\neg(p \wedge q)$ each have exactly $n/2$ supporters, and for odd $n \ge 3$ the propositions $p$, $q$ and $\neg(p \wedge q)$ each have exactly $(n+1)/2$ supporters.

## Sources

- M. Pauly and M. van Hees, "Logical Constraints on Judgement Aggregation", *Journal of Philosophical Logic* 35(6) (2006), 569–585, <https://doi.org/10.1007/s10992-005-9011-x>; published version, in the University of Groningen repository: <https://pure.rug.nl/ws/files/9850537/journalphillogic.pdf>. Theorem 1, stated there as an established result of List and Pettit, with the definitions of anonymity and systematicity in Section 3.
- C. List and P. Pettit, "Aggregating Sets of Judgments: An Impossibility Result", *Economics and Philosophy* 18 (2002), 89–110, <https://doi.org/10.1017/S0266267102001098>: the original theorem, for a more general agenda and judgement sets, cited for attribution.
