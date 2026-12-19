# Li–Li conjecture on network coding for multiple unicast in undirected networks

In an undirected network with edge capacities and $k$ source–sink pairs, is the largest rate achievable by network coding always equal to the largest concurrent fractional multicommodity flow rate? Li and Li conjectured that it is, so that coding never beats routing for multiple unicast sessions in undirected graphs.

An instance consists of a finite undirected graph $G=(V,E)$, capacities $c:E\to\mathbb{Q}_{>0}$, and $k\ge1$ pairs $(s_1,t_1),\dots,(s_k,t_k)$ of vertices with $s_i\ne t_i$. Its routing rate $r_{\mathrm{flow}}$ is the largest $\lambda\ge0$ for which there are flows $f_1,\dots,f_k$, where $f_i$ sends $\lambda$ units from $s_i$ to $t_i$ along the edges in either direction, with

$$
\sum_{i=1}^{k}\bigl(f_i(u\to v)+f_i(v\to u)\bigr)\le c(uv)\quad\text{for every }uv\in E .
$$

Its coding rate $r_{\mathrm{code}}$ is the supremum of rates achievable by network codes in the model of Harvey, Kleinberg and Lehman: each edge $uv$ splits its capacity as $c(uv)=c(u\to v)+c(v\to u)$ between its two directions, and the code uses a finite alphabet $\Sigma$ with $|\Sigma|\ge2$ and a block length $m\ge1$. Source $s_i$ holds a message $M_i$ uniformly distributed on $\Sigma^{\lceil r m\rceil}$, independently of the other messages. The code is causal and finite: it sends finitely many symbols of $\Sigma$, in a fixed order, and each symbol sent on an arc $u\to v$ is a function of the messages held at $u$ and of the symbols that reached $u$ earlier in that order. Over the whole code, arc $u\to v$ carries at most $c(u\to v)\,m$ symbols, so capacity is measured in units of $\log_2|\Sigma|$ bits and the alphabet size cancels from the rate. Every sink $t_i$ recovers $M_i$ without error. A rate $r\ge0$ is achievable if such a code exists for some capacity split, $\Sigma$ and $m$, and $r_{\mathrm{code}}$ is the supremum of the achievable rates. The condition $|\Sigma|\ge2$ excludes the one-letter alphabet, whose messages carry no information and would make every rate achievable.

Routing is a special case of coding, so $r_{\mathrm{flow}}\le r_{\mathrm{code}}$ always. The conjecture states that

$$
r_{\mathrm{code}}=r_{\mathrm{flow}}
$$

for every instance. It concerns undirected graphs only: in directed networks coding can exceed routing by large factors.

## What would settle it

A proof that every undirected multiple-unicast instance has coding rate equal to routing rate settles it positively. An explicit undirected instance with $r_{\mathrm{code}}>r_{\mathrm{flow}}$, certified by a network code and a dual (cut or metric) bound on $r_{\mathrm{flow}}$, refutes it.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status.

In undirected graphs the coding rate is at most the sparsity of every cut, so the flow–cut gap bounds the coding advantage by $O(\log k)$; the conjecture therefore holds whenever flow equals sparsest cut, for instance when $k\le2$. Harvey, Kleinberg and Lehman, and Adler, Harvey, Jain, Kleinberg and Lehman, confirm it on further families where flow and cut differ, using informational dominance and entropy arguments. Braverman, Garg and Schvartzman (ITCS 2017) show that if some instance has coding gain above 1, then some instances have gain growing like a power of $\log|E|$. Assuming the conjecture yields lower bounds in other areas, such as for external-memory sorting (Farhadi, Hajiaghayi, Larsen and Shi, STOC 2019).

Unrefereed preprints from October 2026 claim to refute the conjecture. Zhang, Li and Li (arXiv:2610.09367v1) claim a connected subcubic network with unit capacities on which a binary linear block code achieves a common rate strictly above the fractional routing rate, and Li, Li and Liu (arXiv:2610.20079v3) claim a counterexample with an application to external-memory integer sorting. As of 2026-12-12, no refereed acceptance of either is verified, and this page does not rely on them.

## Depends on

None.

## Proof depends on

None.

## Background

- [Solvability of network coding is undecidable](../network-coding-solvability-is-undecidable.md)

## Sources

- Zongpeng Li and Baochun Li, "Network Coding: The Case of Multiple Unicast Sessions", *Proceedings of the 42nd Annual Allerton Conference on Communication, Control, and Computing*, 2004 (poses the conjecture).
- Nicholas J. A. Harvey, Robert Kleinberg and April Rasala Lehman, "On the Capacity of Information Networks", *IEEE Transactions on Information Theory* 52(6) (2006), https://doi.org/10.1109/TIT.2006.874531.
- Micah Adler, Nicholas J. A. Harvey, Kamal Jain, Robert Kleinberg and April Rasala Lehman, "On the Capacity of Information Networks", *SODA 2006*.
- Xindan Zhang, Baochun Li and Zongpeng Li, "Network Coding Can Beat Routing in Undirected Multiple-Unicast Networks", arXiv:2610.09367v1 (2026), https://arxiv.org/abs/2610.09367v1 (unrefereed preprint).
- Baochun Li, Zongpeng Li and Sirui Liu, "Undirected Multiple-Unicast Network Coding and Faster External-Memory Integer Sorting", arXiv:2610.20079v3 (2026), https://arxiv.org/abs/2610.20079v3 (unrefereed preprint).
