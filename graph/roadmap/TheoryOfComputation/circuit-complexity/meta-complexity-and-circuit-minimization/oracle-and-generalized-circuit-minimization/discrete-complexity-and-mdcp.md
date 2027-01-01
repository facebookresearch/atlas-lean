# Discrete complexity and the problem MDCP

Let $V$ be a finite set and $\mathcal{B} = \{B_1, \dots, B_m\}$ a family of nonempty subsets of $V$, called generators. A construction of a set $A \subseteq V$ from $\mathcal{B}$ is a sequence $B_1, \dots, B_m, E_1, \dots, E_\ell$ of subsets of $V$ with $E_\ell = A$ in which every $E_j$ is the union or the intersection of two sets that occur earlier in the sequence, or the complement $V \setminus U$ of a set $U$ that occurs earlier. The discrete complexity $D(A \mid \mathcal{B})$ of $A$ with respect to $\mathcal{B}$ is the least number $\ell$ of such operations in a construction of $A$, with $D(B \mid \mathcal{B}) = 0$ for $B \in \mathcal{B}$, and it is infinite when $A$ has no construction.

The decision problem MDCP, for minimum discrete complexity, takes as input a positive integer $n$ written in unary, which fixes the ground set $V = [n] = \{1, \dots, n\}$, a target set $A \subseteq V$, a family $\mathcal{B}$ of nonempty subsets of $V$ and an integer $s$, and accepts exactly when $D(A \mid \mathcal{B}) \le s$.

## Remarks

The source's claims beyond the statement above. For $V = \{0, 1\}^m$ and the family of the coordinate sets $x_i = \{w \in \{0, 1\}^m : w_i = 1\}$, the smallest number of gates, each an AND, an OR or a NOT, in a Boolean circuit computing $f : \{0, 1\}^m \to \{0, 1\}$ is $D(f^{-1}(1) \mid \{x_1, \dots, x_m\})$, so discrete complexity extends [circuit complexity](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md) to other generators. MDCP belongs to NP and includes [MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md) as a special case (§1.1, p. 22:4).

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Ilango, B. Loff and I. C. Oliveira, *NP-hardness of circuit minimization for multi-output functions*, in 35th Computational Complexity Conference (CCC 2020), LIPIcs 169, Article 22, 22:1–22:36, doi:[10.4230/LIPIcs.CCC.2020.22](https://doi.org/10.4230/LIPIcs.CCC.2020.22), licensed CC BY: §1.1, p. 22:4, for generators, constructions, discrete complexity, the circuit case and Definition 3 (MDCP), with the remark that MDCP lies in NP and is more general than MCSP; §3.1, pp. 22:14–22:15, for the same definitions.
