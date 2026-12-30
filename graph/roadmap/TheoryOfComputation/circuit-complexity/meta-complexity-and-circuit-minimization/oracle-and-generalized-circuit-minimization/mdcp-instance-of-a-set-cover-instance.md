# The MDCP instance of a bounded set cover instance

Let $(1^n, \mathcal{S})$ be an instance of the [$r$-bounded set cover problem](bounded-set-cover-hard-to-approximate.md) in which $n$ is a power of two, and let $t = \log_2 n$. Let $V = [n^3] = \{1, \dots, n^3\}$, partitioned into $n$ blocks $V_1, \dots, V_n$ of $n^2$ elements each, and identify $V$ with $\{0, 1\}^{3t}$ by a fixed bijection. Let $\mathcal{F} = \{F_1, \dots, F_{3t}\}$ be the coordinate sets, $F_j = \{v \in V : v_j = 1\}$.

For a set $A \subseteq V$ write $A_i = A \cap V_i$ and $\mathcal{A}_{-i} = \{A_1, \dots, A_{i-1}, A_{i+1}, \dots, A_n\}$. The set $A$ is critical if

$$
D(A \mid \mathcal{F} \cup \mathcal{A}_{-i}) > n \log_2 n \quad \text{for every } i \in [n],
$$

with $D$ the [discrete complexity](discrete-complexity-and-mdcp.md), used here with the same definition for families of generators that may contain the empty set. For $S \in \mathcal{S}$ let $W_S = \bigcup_{i \in S} A_i$, and let $\mathcal{B}_{\mathcal{S}} = \mathcal{F} \cup \{W_S : S \in \mathcal{S}\}$. For an integer $s$, the MDCP instance of $(1^n, \mathcal{S})$ with target $A$ and threshold $s$ is $(1^{n^3}, A, \mathcal{B}_{\mathcal{S}}, s)$, with the ground set $V = [n^3]$, the target set $A$, the family $\mathcal{B}_{\mathcal{S}}$ of generators and the threshold $s$. It is an input of MDCP when every set $W_S$ is nonempty.

## Depends on

- [Discrete complexity and the problem MDCP](discrete-complexity-and-mdcp.md)
- [Bounded set cover is NP-hard to approximate within any constant factor](bounded-set-cover-hard-to-approximate.md)

## Proof depends on

None.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, *NP-hardness of circuit minimization for multi-output functions*, in 35th Computational Complexity Conference (CCC 2020), LIPIcs 169, Article 22, 22:1–22:36, doi:[10.4230/LIPIcs.CCC.2020.22](https://doi.org/10.4230/LIPIcs.CCC.2020.22): §3.2, p. 22:15, for the ground set $[n^3]$ split into $n$ blocks of size $n^2$ and viewed as $\{0, 1\}^{3 \log n}$, which needs $n$ to be a power of two, the coordinate sets, the families $\mathcal{A}_{-i}$ and critical sets, and p. 22:16 for the sets $W_S$, the family $\mathcal{B}_{\mathcal{S}}$ and the output triple $(1^{n^3}, A, \mathcal{B}_{\mathcal{S}})$.
