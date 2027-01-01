# The scale function of a computably presented totally disconnected locally compact group can be non-computable

Some totally disconnected locally compact group has a computable presentation with a computable sequence of elements on which its scale function, which measures how conjugation stretches compact open subgroups, is not computable.

Let $G$ be a totally disconnected locally compact (t.d.l.c.) group. For $g \in G$ and a compact open subgroup $V$ of $G$ let $m(g, V) = |gVg^{-1} : V \cap gVg^{-1}|$; the *scale* of $g$ is $s(g) = \min_V m(g, V)$, the minimum over all compact open subgroups $V$, a positive integer (Willis). A subtree $T$ of the tree $\mathbb{N}^*$ of finite sequences of natural numbers is *computably locally compact* if it is computable, has no leaves, and for some $k \in \mathbb{N}$ there is a computable $H \colon \mathbb{N}^k \times \mathbb{N} \to \mathbb{N}$ with $\rho(i) \le H(\rho \restriction k, i)$ for every $\rho \in T$ of length greater than $k$ and every $i < |\rho|$. A *computable Baire presentation* of $G$ is a topological group $([T], \mathrm{Mult}, \mathrm{Inv})$ isomorphic to $G$, where $[T]$ is the space of infinite paths of a computably locally compact tree $T$ and $\mathrm{Mult} \colon [T] \times [T] \to [T]$ and $\mathrm{Inv} \colon [T] \to [T]$ are computable (by oracle Turing machines).

**Theorem (Melnikov and Nies, with Willis).** There are a computable Baire presentation $([T], \mathrm{Mult}, \mathrm{Inv})$ of a t.d.l.c. group $G$ and a computable sequence $(g_i)_{i \ge 1}$ of paths on $T$ such that the function $i \mapsto s(g_i)$ is not computable. Moreover, $G$ is elementary in the sense of Wesolek (Theorem 11.8 of arXiv:2204.09878v6).

In particular the scale function of $G$ is not computable for this presentation, although it is always computably approximable from above (Fact 8.8 of the source). The source leaves open whether some computably presented t.d.l.c. group has non-computable scale function for every one of its computable presentations. By contrast, the source shows that for computably presented t.d.l.c. groups the Haar measure and the modular function are computable, and so are Cayley–Abels graphs in the compactly generated case.

## Depends on

- [Group](../../group-basics/group.md)
- [Topological group](../../../Topology/topological-groups/topological-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Halting is undecidable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

- Prove that if $(G_i)_{i \in \mathbb{N}^+}$ is a uniform sequence of computable Baire presentations with a uniform $k \in \mathbb{N}^+$ and uniformly computable compact open subgroups $U_i \le G_i$, then the local direct product $\bigoplus_{i \in \mathbb{N}^+} (G_i, U_i)$ admits a computable Baire presentation (Melnikov and Nies, 2026, arXiv:2204.09878v6, Section 9, Proposition 9.5, p. 28).
- Prove that for every computable $c$-bounded permutation $\alpha$ of $\mathbb{Z}$ (meaning $|\alpha(z) - z| \le c$ for all $z \in \mathbb{Z}$), the continuous automorphism $\hat{\alpha}$ of the additive group $H = \mathbb{F}_2((t))$ that moves the coefficient at position $k$ to position $\alpha(k)$, so that the new coefficient at position $j$ is the old one at position $\alpha^{-1}(j)$, is computable on the computable Baire presentation $[Q]$ of $H$, uniformly in $c$ and an index for $\alpha$ (Melnikov and Nies, 2026, arXiv:2204.09878v6, Appendix 1, Claim 11.9, p. 35).
- Take a computable increasing sequence $(K_n)_{n \in \mathbb{Z}}$ of finite stages of the halting set $K$, with $K_n = \emptyset$ for $n < 0$ and new elements only at even $n$. If $i \notin K$, let $\beta_i(z) = z + 2$ for every even $z$ and $\beta_i(z) = z - 2$ for every odd $z$. If $i$ first enters at the even stage $n$, use this rule for $z < n$, put $\beta_i(n) = n - 1$ and let $\beta_i(z) = z$ for $z > n$. Prove that $\beta_i$ is a $2$-bounded permutation of $\mathbb{Z}$, computable uniformly in $i$: below $n$ the even positions fill the even positions up to $n$, the odd ones fill the odd positions up to $n - 3$, and $n$ fills $n - 1$ (construction of Melnikov and Nies, 2026, arXiv:2204.09878v6, Appendix 1, proof of Theorem 11.8, p. 35).
- Prove that if $i \notin K$ then the induced automorphism $\hat{\beta}_i$ of $H$ satisfies $s_H(\hat{\beta}_i) = 2$ (stated without proof in Melnikov and Nies, 2026, arXiv:2204.09878v6, Appendix 1, proof of Theorem 11.8, p. 35).
- Prove that if $i \in K$, then $\hat{\beta}_i$ leaves invariant a compact open subgroup of $H$ and satisfies $s_H(\hat{\beta}_i) = 1$ (Melnikov and Nies, 2026, arXiv:2204.09878v6, Appendix 1, proof of Theorem 11.8, p. 35).
- Prove that the split extension $G_i = \mathbb{Z} \ltimes_{\gamma_i} H$ and its normal subgroup $H$ have the same compact open subgroups (stated without proof in Melnikov and Nies, 2026, arXiv:2204.09878v6, Appendix 1, proof of Theorem 11.8, p. 36).
- Prove that for the generator $g_i$ of $\mathbb{Z}$ in $G_i$ with $g_i h g_i^{-1} = \hat{\beta}_i(h)$ for every $h \in H$, the scale satisfies $s_{G_i}(g_i) = s_H(\hat{\beta}_i)$ (Melnikov and Nies, 2026, arXiv:2204.09878v6, Appendix 1, proof of Theorem 11.8, p. 36).
- Prove that for the local direct product $G = \bigoplus_{i \in \mathbb{N}^+} (G_i, \mathbb{F}_2[[t]])$ and the image $g^i$ of $g_i$ under the canonical embedding $G_i \to G$, the scale satisfies $s_G(g^i) = s_{G_i}(g_i)$ for every $i \in \mathbb{N}^+$, by projecting to $G_i$ and by taking products with compact open subgroups of the other factors (Melnikov and Nies, 2026, arXiv:2204.09878v6, Appendix 1, proof of Theorem 11.8, p. 36).

Let $H$ be the additive group of $\mathbb{F}_2((t))$. Willis gave automorphisms $\pi_t$ ($t \in \mathbb{N}$) and $\pi$ of $H$ with $\pi_t \to \pi$, $s(\pi_t) = 1$ and $s(\pi) = 2$. Uniformly in $i$, the proof builds the split extension $G_i = \mathbb{Z} \ltimes H$ for an automorphism $\hat\beta_i$ that follows $\pi$ while $i$ has not entered the halting set $K$ and switches to following $\pi_t$ if $i$ enters $K$ at stage $t$, so that the generator $g_i$ of $\mathbb{Z}$ has scale $2$ if $i \notin K$ and $1$ otherwise. The group $G$ is a computable local direct product of the $G_i$ over compact open subgroups $U_i$ (via Proposition 9.5), and computing $i \mapsto s(g_i)$ would decide $K$. A good expansion links Willis's example of a discontinuous scale function on $\mathrm{Aut}(H)$ and the computable presentation of local direct products.

## Sources

- A. Melnikov and A. Nies, "Computably totally disconnected locally compact groups", *The Journal of Symbolic Logic*, 2026, pp. 1–52, doi:10.1017/jsl.2026.10222; read as arXiv:2204.09878v6, <https://arxiv.org/abs/2204.09878v6>: Theorem 11.8 (Appendix 1, with George Willis) and its proof, Definition 2.4, Definition 7.1, Fact 8.8, the definition of the scale function and the summary of results in Section 1, in the numbering of arXiv:2204.09878v6.
- arXiv:2204.09878v6 (2026), read; published as A. Melnikov and A. Nies, "Computably totally disconnected locally compact groups", *The Journal of Symbolic Logic* (2026), 1–52, doi:10.1017/jsl.2026.10222.
