# Ambainis–Childs–Reichardt–Špalek–Zhang: any AND-OR formula of size $N$ in $N^{1/2+o(1)}$ quantum queries

After classical preprocessing of the formula alone, every read-once AND-OR formula on N inputs can be evaluated by phase estimation on a discrete-time quantum walk with N^{1/2+o(1)} queries and time, and with O(√N) queries when the formula is approximately balanced in an explicit weighted sense.

**Theorem (Ambainis–Childs–Reichardt–Špalek–Zhang, 2010).** Let $\varphi$ be a read-once formula on $N$ variables over the gates AND, OR and NOT (each occurrence of a variable counted separately), written as a NAND formula with tree $T(\varphi)$; for a vertex $v$ let $s_v$ be the number of leaves below $v$. The input $x \in \{0,1\}^N$ is accessed through the phase oracle $O_x : |b, i\rangle \mapsto (-1)^{b x_i} |b, i\rangle$. Define, with maxima over paths $\xi$ from the root $r$ to a leaf,

$$
\sigma_-(r) = \max_{\xi} \sum_{w \in \xi,\ \wedge(w) = 0} \frac{1}{\sqrt{s_w}}, \qquad \sigma_+(r) = \max_{\xi} \sum_{w \in \xi,\ \wedge(w) = 1} s_w,
$$

where $\wedge(w)$ is the value of the subformula at $w$, and let $H$ be the weighted adjacency matrix of $T(\varphi)$ with an attached tail, with edge weights $(s_v/s_p)^{1/4}$ as in the paper. A family of formulas is *approximately balanced* if $\sigma_-(r) = O(1)$, $\sigma_+(r) = O(N)$ and $\|H\| = O(1)$ uniformly in the family for all inputs; this holds, for instance, when for a fixed $\beta \in (0, 1/2]$ every vertex $v$ and grandchild $c$ of $v$ satisfy $s_c \le (1 - \beta) s_v$.

(a) After classical preprocessing that depends only on $\varphi$ and takes time polynomial in $N$, there is a quantum algorithm that evaluates $\varphi(x)$ with error probability below $1/3$ using $N^{1/2 + O(1/\sqrt{\log N})}$ queries to $O_x$, and running time $N^{1/2 + O(1/\sqrt{\log N})}$ assuming unit-cost coherent access to the preprocessed string.

(b) For an approximately balanced family, the same algorithm uses $O(\sqrt{N})$ queries and running time $\sqrt{N} (\log N)^{O(1)}$.

## Expansion

If $\varphi(x) = 0$ then $H$ has a normalized zero-energy eigenvector with large overlap on the root tail, while if $\varphi(x) = 1$ then $H$ has no eigenvector with energy in an interval around zero of width of order $1/\sqrt{\sigma_-(r)\sigma_+(r)}$ that overlaps the root; these spectral facts follow by induction on subtrees. A coined discrete-time quantum walk $U = O_x U_0$, built from the preprocessed walk $U_0$ for the all-zero-leaf Hamiltonian and one oracle call, has the eigenphases determined by $H/\|H_0\|$, and quantum phase estimation on $U$ from the root state with precision of order $1/(\sigma_-(r)\sigma_+(r))^{1/2}$ distinguishes the two cases using $O(\sqrt{\sigma_-(r)\sigma_+(r)}\,\|H\|)$ controlled applications of $U$, which is $O(\sqrt{N})$ in the approximately balanced case. For general formulas the preprocessing first rebalances $\varphi$ by the Bshouty–Cleve–Eberly construction into an equivalent formula of depth $O(k \log N)$ and size $N^{1 + 1/\log_2 k}$, and the choice of $k$ optimizing the bound gives (a).

Key unstated prerequisites needed before this node is ready for formalization:

- Read-once AND-OR and NAND formulas, their trees, and the quantities $s_v$, $\sigma_-(r)$, $\sigma_+(r)$.
- The zero-energy eigenvector condition and the spectral-gap estimate for the weighted formula Hamiltonian.
- Coined discrete-time quantum walks realizing a given Hermitian matrix (Szegedy-type construction) and phase estimation on them.
- Formula rebalancing (Bshouty–Cleve–Eberly) with controlled depth and size blow-up.

## Depends on

- [Ambainis adversary bound](../../../../ComputerScience/quantum-algorithms/quantum-query-lower-bounds/ambainis-adversary-bound.md)

## Proof depends on

- [Szegedy quantum walk operator](../szegedy-quantum-walk-operator.md)
- [Quantum phase estimation](../../../../ComputerScience/quantum-algorithms/quantum-phase-estimation.md)

## Sources

- A. Ambainis, A. M. Childs, B. W. Reichardt, R. Špalek and S. Zhang, “Any AND-OR formula of size N can be evaluated in time N^{1/2+o(1)} on a quantum computer”, *SIAM Journal on Computing* 39(6) (2010), 2513–2530, [doi:10.1137/080712167](https://doi.org/10.1137/080712167) (numbering as in the author version arXiv:quant-ph/0703015: Definitions 2 and 3 for the weighted Hamiltonian and approximate balance, Theorems 2 and 5 for the spectral conditions, Theorem 9 and Lemma 10 for the algorithm and rebalancing; Theorem 1 for the general bound).
