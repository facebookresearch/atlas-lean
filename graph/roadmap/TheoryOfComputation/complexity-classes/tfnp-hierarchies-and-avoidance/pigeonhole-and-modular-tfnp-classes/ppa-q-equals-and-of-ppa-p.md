# PPA_q equals the &-combination of PPA_p over the primes p dividing q, and PPA_p is closed under Turing reductions

For every integer $q\ge2$,

$$
\mathsf{PPA}_q=\mathop{\&}_{p\ \mathrm{prime},\ p\mid q}\mathsf{PPA}_p .
$$

In particular $\mathsf{PPA}_{p^k}=\mathsf{PPA}_p$ for every prime power, a total-search analogue of the Beigel–Gill collapse $\mathrm{Mod}_{p^k}\mathsf P=\mathrm{Mod}_p\mathsf P$. Moreover $\mathsf{FP}^{\mathsf{PPA}_p}=\mathsf{PPA}_p$ for every prime $p$, $\mathsf{PPAD}\subseteq\mathsf{PPA}_q$ for every $q$, and for $q$ not a prime power $\mathsf{PPA}_q$ is not closed under black-box Turing reductions.

## Proof sketch

In Göös et al. (arXiv:1912.04467v2, §3, pp. 11–13), Theorem 1 splits into the coprime case $\mathsf{PPA}_{qr} = \mathsf{PPA}_q \,\&\, \mathsf{PPA}_r$ (§3.1, p. 12) and the prime-power case $\mathsf{PPA}_{p^k} = \mathsf{PPA}_p$ (§3.2, pp. 12–13).

For $\mathsf{PPA}_q \,\&\, \mathsf{PPA}_r \subseteq \mathsf{PPA}_{qr}$ (which does not require $q$ and $r$ to be coprime, so it also gives $\mathsf{PPA}_p \subseteq \mathsf{PPA}_{p^k}$; §3.2, p. 12), reduce $\mathrm{LONELY}_q \,\&\, \mathrm{LONELY}_r$ to LONELY$_{qr}$ (§3.1, p. 12): on an instance $(C, V^*, 0)$ encoding a $q$-dimensional matching $G=(V,E)$ with $|V^*|\not\equiv 0\pmod q$, form the $qr$-dimensional matching $\overline G$ on $\overline V = V\times[r]$ with hyperedges $e\times[r]$ for $e\in E$ and designated set $\overline V^* = V^*\times[r]$ (so $|\overline V^*|\not\equiv 0\pmod{qr}$, and $(v,i)$ is isolated in $\overline G$ iff $v$ is isolated in $G$); the $b=1$ branch is symmetric.

For $\mathsf{PPA}_{qr} \subseteq \mathsf{PPA}_q \,\&\, \mathsf{PPA}_r$ with $\gcd(q,r)=1$, reduce BIPARTITE$_{qr}$ to $\mathrm{BIPARTITE}_q \,\&\, \mathrm{BIPARTITE}_r$ (§3.1, p. 12): given $(G,v^*)$, first check locally whether $\deg(v^*)\equiv 0\pmod{qr}$, in which case $v^*$ is already a trivial solution and no further reduction is needed; otherwise coprimality gives $\deg(v^*)\not\equiv 0\pmod q$ or $\deg(v^*)\not\equiv 0\pmod r$, and viewing $(G,v^*)$ as an instance of BIPARTITE$_q$ or BIPARTITE$_r$ accordingly yields a vertex whose degree is not divisible by $q$ (or $r$), hence not divisible by $qr$.

For $\mathsf{PPA}_{p^k}\subseteq\mathsf{PPA}_p$, reduce LONELY$_{p^k}$ to LONELY$_p$ (§3.2, Fact 3.1, pp. 12–13): let $p^t$ ($0\le t<k$) be the largest power of $p$ dividing $|V^*|$, take $\overline V = \binom{V}{p^t}$ and $\overline V^* = \binom{V^*}{p^t}$ (so $|\overline V|\equiv 0\pmod p$ and $|\overline V^*|\not\equiv 0\pmod p$ by Fact 3.1, (3.1)), and partition each $\binom{e}{i}$ ($1\le i\le p^t$) canonically into size-$p$ subsets with cyclic orderings (Fact 3.1, (3.2)) to form local $p$-hyperedges so that $\overline v\in\overline V$ is isolated iff every $v\in\overline v$ is isolated in $G$. Theorem 1 follows by combining the two cases (§3, p. 11).

## Depends on

- [The class PPA_q](../../../not-yet-classified/part-05/part-02/modular-total-search/ppamod.md)
- [BIPARTITE_q](../../../not-yet-classified/part-05/part-02/modular-total-search/bipartite-mod.md)
- [The class of the operator & on finitely many classes](../../../not-yet-classified/part-05/part-02/modular-total-search/big-and-class.md)

## Proof depends on

- [The Buss–Johnson operator on two search problems](../../../not-yet-classified/part-05/part-02/modular-total-search/and-problem.md)
- [The class M₀ & M₁](../../../not-yet-classified/part-05/part-02/modular-total-search/and-class.md)
- [LONELY_q](../../../not-yet-classified/part-05/part-02/modular-total-search/lonely-mod.md)
- [LONELY_q defines the class PPA_q](../../../not-yet-classified/part-05/part-02/modular-total-search/syntactic-class-lonely-mod.md)

## Sources

- Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Theorem 1 (§1.1, p. 2), §3 and §§3.1–3.2 (pp. 11–13, Fact 3.1), §7.1 (pp. 29–30) and §7.3 (Theorem 4 and Theorem 11, pp. 30–32).
- Alexandros Hollender, "The Classes PPA-k: Existence from Arguments Modulo k", WINE (2019), arXiv:1912.03729.
