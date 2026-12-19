# NP versus P/poly: polynomial-size circuits for NP

Do NP-complete problems have polynomial-size Boolean circuits? The conjecture states $\mathsf{NP} \not\subseteq \mathsf{P/poly}$: some language in NP, for example SAT, has no family of circuits whose size is bounded by a polynomial in the input length.

A language $L \subseteq \{0,1\}^*$ is in $\mathsf{P/poly}$ when there are a polynomial $p$ and Boolean circuits $(C_n)_{n \ge 0}$ over $\wedge$, $\vee$ of fan-in at most $2$ and $\neg$, with no uniformity requirement, such that $C_n$ has $n$ inputs and at most $p(n)$ gates and $C_n(x) = 1$ exactly when $x \in L$, for every $x \in \{0,1\}^n$. Equivalently, $L$ is decided in polynomial time with advice strings of polynomial length depending only on $|x|$.

**Conjecture.** $\mathsf{NP} \not\subseteq \mathsf{P/poly}$.

Since $\mathsf{P/poly}$ is closed under polynomial-time many-one reductions and SAT is $\mathsf{NP}$-complete, the conjecture is equivalent to $\mathrm{SAT} \notin \mathsf{P/poly}$.

A related open problem asks for the strongest collapse that $\mathsf{NP} \subseteq \mathsf{P/poly}$ forces. Karp and Lipton show it gives $\mathsf{PH} = \Sigma_2^p$; Köbler and Watanabe improve this to $\mathsf{PH} \subseteq \mathsf{ZPP}^{\mathsf{NP}}$, and Cai to $\mathsf{PH} = \mathsf{S}_2^p \subseteq \mathsf{ZPP}^{\mathsf{NP}}$.

## Depends on

- [The complexity class NP](../../the-classes-p-np-and-conp/np.md)
- [Polynomial time with polynomial advice](../../time-and-space-complexity-classes/ppoly.md)

## Proof depends on

None.

## What would settle it

- A superpolynomial lower bound on the circuit size of SAT, or of any language in $\mathsf{NP}$, would prove the conjecture; since $\mathsf{P} \subseteq \mathsf{P/poly}$, it would also give $\mathsf{P} \ne \mathsf{NP}$.
- Polynomial-size circuits for SAT would refute it and, by the [Karp-Lipton theorem](../../karp-lipton.md), collapse the polynomial hierarchy to its second level.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. The best known lower bounds for circuits over the full binary basis computing explicit functions are linear, of the form $3.1n - o(n)$ (Li and Yang, improving Find, Golovnev, Hirsch and Kulikov). Kannan shows that for each fixed $k$ some language in $\Sigma_2^p$ has no circuits of size $O(n^k)$. Proof techniques face the relativization, natural proofs (Razborov and Rudich) and algebrization (Aaronson and Wigderson) barriers.

## Sources

- R. M. Karp and R. J. Lipton, "Some connections between nonuniform and uniform complexity classes", *Proceedings of the Twelfth Annual ACM Symposium on Theory of Computing (STOC 1980)*, 302–309, https://doi.org/10.1145/800141.804678.
- R. Kannan, "Circuit-size lower bounds and non-reducibility to sparse sets", *Information and Control* 55(1–3) (1982), 40–56, https://doi.org/10.1016/S0019-9958(82)90382-5.
- J. Köbler and O. Watanabe, "New collapse consequences of NP having small circuits", *SIAM Journal on Computing* 28(1) (1998), 311–324, https://doi.org/10.1137/S0097539795296206.
- J.-Y. Cai, "$\mathrm{S}_2^p \subseteq \mathrm{ZPP}^{\mathrm{NP}}$", *Journal of Computer and System Sciences* 73(1) (2007), 25–35, https://doi.org/10.1016/j.jcss.2003.07.015.
- A. A. Razborov and S. Rudich, "Natural proofs", *Journal of Computer and System Sciences* 55(1) (1997), 24–35, https://doi.org/10.1006/jcss.1997.1494.
- S. Aaronson and A. Wigderson, "Algebrization: a new barrier in complexity theory", *ACM Transactions on Computation Theory* 1(1) (2009), Article 2, https://doi.org/10.1145/1490270.1490272.
- M. G. Find, A. Golovnev, E. A. Hirsch and A. S. Kulikov, "A better-than-3n lower bound for the circuit complexity of an explicit function", *57th Annual Symposium on Foundations of Computer Science (FOCS 2016)*, 89–98, https://doi.org/10.1109/FOCS.2016.19.
- J. Li and T. Yang, "3.1n − o(n) circuit lower bounds for explicit functions", *Proceedings of the 54th Annual ACM Symposium on Theory of Computing (STOC 2022)*, 1180–1193, https://doi.org/10.1145/3519935.3519976.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, https://doi.org/10.1017/CBO9780511804090.
