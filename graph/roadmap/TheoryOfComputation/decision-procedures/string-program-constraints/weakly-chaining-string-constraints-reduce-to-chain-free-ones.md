# Weakly chaining string constraints reduce to chain-free ones

Every weakly chaining string formula can be transformed, by an algorithm, into an equisatisfiable chain-free formula over a larger alphabet.

Use the string formulas, splitting graphs, benign chains and weakly chaining formulas of [chain-free string constraints](chain-free-string-constraints.md). There is an algorithm that, given a weakly chaining formula $\Psi$ over a finite alphabet $\Sigma$, with its automata and transducers written out, computes a finite alphabet $\Sigma' \supseteq \Sigma$ and a chain-free formula $\Psi'$ over $\Sigma'$ such that $\Psi'$ is satisfiable if and only if $\Psi$ is.

## Depends on

- [Chain-free string constraints](chain-free-string-constraints.md)

## Proof depends on

None.

## Expansion

The source proves this as its Theorem 1, clause by clause, by induction on the number of relational constraints that label benign chains of the clause's splitting graph; its proof gives the algorithm.

Take a benign chain. Its positions may be taken to be left positions, of left-sided constraints $R_i(x_i, t_i)$, $0 \le i \le n$, with length-preserving relations, where $x_{i+1}$ (indices modulo $n + 1$) occurs in $t_i$. Since the relations are length-preserving, the values of $x_0, \dots, x_n$ all have the same length, so the rest $t'_i$ of $t_i$, after removing one occurrence of $x_{i+1}$, has length $0$, and $R_i(x_i, t_i)$ amounts to $R_i(x_i, x_{i+1}) \wedge |t'_i| = 0$. If $x_{i_1}, \dots, x_{i_k}$ are the distinct variables among $x_0, \dots, x_n$, each $R_i$ becomes a length-preserving $k$-tape automaton $A_i$ that reads the tracks of $x_i$ and $x_{i+1}$ with $R_i$, and the intersection $A$ of $A_0, \dots, A_n$ is again length-preserving. The alphabet is extended by the letters of $\Sigma^k$, and the conjunction of the $R_i(x_i, t_i)$ is replaced by

$$A(x) \wedge \bigwedge_{j=1}^{k} \pi_j(x_{i_j}, x) \wedge \bigwedge_{i=0}^{n} |t'_i| = 0,$$

where $x$ is a fresh variable, $A$ is read as an automaton over the letters of $\Sigma^k$, and $\pi_j$ is the length-preserving transducer of the pairs $(w_j, w)$ such that $w$, a word over $\Sigma^k$, has $j$-th track $w_j$. The new formula is equisatisfiable with the old, and the constraints $\pi_j$ label no benign chain, so the count decreases. Nested benign chains are treated in the same way, with the smallest set of positions that contains the chain and every benign chain through one of its positions, a strongly connected set, in place of the chain: the conference version sketches this case, and the extended report gives it, with Lemma 2 showing that every chain of the new splitting graph is one of the old.

## Sources

- P. A. Abdulla, M. F. Atig, B. P. Diep, L. Holík and P. Janků, "Chain-free string constraints", Automated Technology for Verification and Analysis (ATVA 2019), Lecture Notes in Computer Science 11781, Springer, 2019, pp. 277–293, doi:[10.1007/978-3-030-31784-3_16](https://doi.org/10.1007/978-3-030-31784-3_16): Section 5 (Theorem 1 and its proof, with the case of nested chains sketched); extended technical report arXiv:2307.03970v1 (author list there run together as "Mohamed Faouzi Atig Bui Phi Diep"), <https://arxiv.org/abs/2307.03970v1>: Section 5 (Theorem 1 and its proof, with nested chains and Lemma 2).
