# Derandomizing Merlin–Arthur: MA versus NP

Can Merlin–Arthur proof systems be derandomized unconditionally? The question asks whether $\mathsf{MA} = \mathsf{NP}$, that is, whether Arthur's randomized polynomial-time check of Merlin's single message can always be replaced by a deterministic check of a polynomial-length certificate.

A language $L$ is in $\mathsf{MA}$ when there are polynomials $p, q$ and a deterministic polynomial-time predicate $R$ such that for every $x$: if $x \in L$, some $w$ with $|w| \le q(|x|)$ makes $\Pr_r[R(x, w, r) = 1] \ge 2/3$; and if $x \notin L$, every such $w$ makes $\Pr_r[R(x, w, r) = 1] \le 1/3$, where $r$ is uniform on $\{0,1\}^{p(|x|)}$. Always $\mathsf{NP} \subseteq \mathsf{MA}$.

**Question.** Is $\mathsf{MA} \subseteq \mathsf{NP}$, so that $\mathsf{MA} = \mathsf{NP}$?

## Depends on

- [The class MA (Merlin–Arthur)](../../../../complexity-classes/time-and-space-complexity-classes/ma.md)
- [The complexity class NP](../../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

None.

## What would settle it

- A proof of $\mathsf{MA} = \mathsf{NP}$ would imply $\mathsf{NEXP} \not\subseteq \mathsf{P/poly}$ (Impagliazzo, Kabanets and Wigderson), so an unconditional derandomization must prove a circuit lower bound.
- A proof of $\mathsf{MA} \ne \mathsf{NP}$ would imply $\mathsf{P} \ne \mathsf{NP}$: if $\mathsf{P} = \mathsf{NP}$, the polynomial hierarchy collapses to $\mathsf{P}$ and $\mathsf{MA} \subseteq \Sigma_2^p$ (Babai) gives $\mathsf{MA} = \mathsf{NP}$.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Known: $\mathsf{NP} \subseteq \mathsf{MA} \subseteq \mathsf{AM} \subseteq \Pi_2^p$ (Babai; Babai and Moran; see [AM is contained in $\Pi_2^p$ (Babai)](../am-subset-pi2.md)). Equality follows from circuit lower bounds: if some language in $\mathrm{DTIME}(2^{O(n)})$ needs circuits of size $2^{\Omega(n)}$, then $\text{promise-}\mathsf{BPP} = \text{promise-}\mathsf{P}$ (Impagliazzo and Wigderson) and hence $\mathsf{MA} = \mathsf{NP}$; Klivans and van Melkebeek derandomize $\mathsf{AM}$ under hardness against nondeterministic circuits. Kabanets and Impagliazzo show that derandomizing polynomial identity testing already forces circuit lower bounds.

## Sources

- L. Babai, "Trading group theory for randomness", *Proceedings of the 17th Annual ACM Symposium on Theory of Computing (STOC 1985)*, 421–429, https://doi.org/10.1145/22145.22192.
- L. Babai and S. Moran, "Arthur–Merlin games: a randomized proof system, and a hierarchy of complexity classes", *Journal of Computer and System Sciences* 36(2) (1988), 254–276, https://doi.org/10.1016/0022-0000(88)90028-1.
- R. Impagliazzo and A. Wigderson, "P = BPP if E requires exponential circuits: derandomizing the XOR lemma", *Proceedings of the 29th Annual ACM Symposium on Theory of Computing (STOC 1997)*, 220–229, https://doi.org/10.1145/258533.258590.
- A. R. Klivans and D. van Melkebeek, "Graph nonisomorphism has subexponential size proofs unless the polynomial-time hierarchy collapses", *SIAM Journal on Computing* 31(5) (2002), 1501–1526, https://doi.org/10.1137/S0097539700389652.
- R. Impagliazzo, V. Kabanets and A. Wigderson, "In search of an easy witness: exponential time vs. probabilistic polynomial time", *Journal of Computer and System Sciences* 65(4) (2002), 672–694, https://doi.org/10.1016/S0022-0000(02)00024-7.
- V. Kabanets and R. Impagliazzo, "Derandomizing polynomial identity tests means proving circuit lower bounds", *Computational Complexity* 13(1–2) (2004), 1–46, https://doi.org/10.1007/s00037-004-0182-6.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, https://doi.org/10.1017/CBO9780511804090.
