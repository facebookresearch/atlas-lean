# AC0 circuits have DNFs with few terms

There is an absolute constant $K > 0$ such that for every depth bound $d \ge 1$ there is a polynomial $P$ with natural-number coefficients with the following property. Let $C$ be a Boolean circuit on $n \ge 1$ inputs with one output, built from NOT gates and AND and OR gates of [arbitrary positive fan-in](../unbounded-fan-in-circuits/ac-signature.md), of depth at most $d$, and let $s$ be its size counting the input nodes. Then there are a DNF $F$ (a set of terms, each a set of literals) using only the variables $x_0, \dots, x_{n-1}$, agreeing with $C$ on every Boolean assignment, and a real number $\mu$ with

$$
\mu \ge \frac{1}{\bigl(K(\log_2(s/n) + d\log_2 d)\bigr)^{d-1}}
$$

such that $F$ has at most $P(n)\cdot s\cdot 2^{n(1-\mu)}$ terms.

## Related topics

- [The class $\mathsf{AC}^0$](../../complexity-classes/time-and-space-complexity-classes/ac0.md): the decision problems decided by families of circuits without mod gates, of polynomial size and bounded depth.

## Sources

- Ruiwen Chen, Valentine Kabanets, Antonina Kolokolova, Ronen Shaltiel and David Zuckerman, "Mining Circuit Lower Bound Proofs for Meta-Algorithms", *Computational Complexity* 24, 2015, https://doi.org/10.1007/s00037-015-0100-0; locators follow the authors' copy of the journal edition <https://www.cs.mun.ca/~kol/papers/shrink-journal.pdf> (Lemma 3.1, p. 16, stating the result of Impagliazzo, Matthews and Paturi without proof, and Section 3.2).
- Russell Impagliazzo, William Matthews and Ramamohan Paturi, "A Satisfiability Algorithm for AC0", *Proceedings of the Twenty-Third Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2012)*, pp. 961–972, https://doi.org/10.1137/1.9781611973099.77; locators follow arXiv:1107.3127v1 <https://arxiv.org/abs/1107.3127v1> (Theorem 1.2: for a circuit $C$ with $cn$ gates and depth $d$, a Las Vegas algorithm that partitions $\{0,1\}^n$ into restrictions on each of which $C$ is constant, in expected time and with expected number of restrictions $\mathrm{poly}(n)|C|2^{n(1-\mu)}$, with $\mu\ge 1/O(\log c+d\log d)^{d-1}$, proved in Section 3 from Lemma 1.4 and Corollary 1.5 of Section 3.2).

Chen et al. state the DNF term bound; the cited theorem of Impagliazzo, Matthews and Paturi gives the bound for a partition into restrictions. In the statement above, the size counts inputs, the allowed gates are explicit, and the polynomial may depend on the depth bound.
