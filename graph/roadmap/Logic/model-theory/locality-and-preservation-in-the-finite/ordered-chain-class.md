# Finite disjoint unions of ordered chains

Use the signature with binary relation symbols $\le$, $S$, and $E$. For integers $2\le m\le n$, let $O_m+\cdots+O_n$ have elements $(i,a)$ with $m\le i\le n$ and $1\le a\le i$. The relation $(i,a)\le(j,b)$ holds exactly when $i=j$ and $a\le b$. The relation $S((i,a),(j,b))$ holds exactly when either $i=j$ and $b=a+1$, or $j=i+1$, $a=i$, and $b=1$. The relation $E((i,a),(j,b))$ holds exactly when $j=i+1$ and $b\le a$. Comparisons between integers use their usual order.

The class $\mathcal C_{\mathrm{ord}}$ consists of the nonempty finite structures isomorphic to disjoint unions of these chains, with the endpoints $m,n$ chosen separately for each summand. In a disjoint union each relation is the union of its interpretations on the disjoint summands.

## Depends on

None.

## Proof depends on

None.

## Sources

- Aliaume Lopez, "When locality meets preservation", Proceedings of the 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022), ACM, 2022, doi:10.1145/3531130.3532498, arXiv:2204.02108v1, Section 5.1, construction preceding Lemma 5.3, p. 19, and end of the proof of Lemma 5.6, p. 23.
