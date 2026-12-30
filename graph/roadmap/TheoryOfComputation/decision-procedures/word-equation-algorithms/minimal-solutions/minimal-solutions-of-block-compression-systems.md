# Minimal solutions of the systems of improved block compression

Every componentwise-minimal natural solution of a system written by improved block compression has entries at most exponential in the number of occurrences of variables, and so gives every parametrised block a length of the same order.

There is a constant $C \ge 1$ such that the following holds. Let $U = V$ be a word equation with $n_v$ occurrences of variables, and let $D$ be the system that [improved block compression](improved-block-compression.md) builds from $U = V$ for some prefix–suffix structure and partition, with parametrised blocks $E_1, \dots, E_k$ of lengths $e_1, \dots, e_k$. Order the natural solutions of $D$ componentwise, and call a solution minimal when no other solution is smaller in this order. If $x_X = \ell_X$, $y_X = r_X$ is a minimal natural solution of $D$, then:

1. every $\ell_X$ and every $r_X$ is at most $C\, (|U| + |V|)\, e^{C n_v}$;
2. every $E_i$ has length $e_i[\ell, r] \le C\, (|U| + |V|)^2\, e^{C n_v}$, where $e_i[\ell, r]$ is the value of $e_i$ at $x_X = \ell_X$, $y_X = r_X$.

When no variable occurs in $U = V$, $D$ has no unknowns, item 1 is empty and every $e_i$ is a constant.

## Proof

The system has at most $2 n_v$ unknowns, each with the inequality $z \ge 1$. Each explicit letter of $U = V$ lies in exactly one parametrised block, and each occurrence of a variable contributes an unknown with coefficient $1$ to at most two blocks, so the constant terms of $e_1, \dots, e_k$ add up to at most $|U| + |V| - n_v$, their coefficients to at most $2 n_v$, and the coefficients of a single $e_i$ to at most $n_v$. Every $e_i$ occurs in at most two equations of $D$; written as $\sum_j n_{i,j} z_j = n_i$, the equations therefore have $\sum_i |n_i| \le 2(|U| + |V| - n_v)$ and $\sum_{i,j} |n_{i,j}| \le 4 n_v$. The [bound on minimal solutions of linear Diophantine systems](exponential-coordinate-bound-for-minimal-positive-solutions.md) then bounds every entry by $(2(|U| + |V|) + 2 n_v)\, e^{4 n_v / e} \le 4 (|U| + |V|)\, e^{4 n_v / e}$, which gives item 1. Each $e_i[\ell, r]$ is at most $n_v$ times the largest entry plus $|U| + |V| - n_v$, which gives item 2.

## Depends on

- [Improved block compression](improved-block-compression.md)

## Proof depends on

- [Exponential coordinate bound for minimal positive Diophantine solutions](exponential-coordinate-bound-for-minimal-positive-solutions.md)

## Sources

- Artur Jeż, "Recompression: a simple and powerful technique for word equations", arXiv:1203.3705v3 (2014), https://arxiv.org/abs/1203.3705v3; published in Journal of the ACM 63(1), Article 4 (2016), https://doi.org/10.1145/2743014; conference version STACS 2013, LIPIcs 20, 233–244, https://doi.org/10.4230/LIPIcs.STACS.2013.233, Lemma 37 and its proof, with Lemma 36 (Section 8, "Minimal solutions of linear Diophantine systems"), the bound on the length of a maximal block in the proof of Lemma 38 (Section 8), and Lemmas 13 and 15 with the properties of small linear Diophantine systems (Section 4, "Maximal blocks")
