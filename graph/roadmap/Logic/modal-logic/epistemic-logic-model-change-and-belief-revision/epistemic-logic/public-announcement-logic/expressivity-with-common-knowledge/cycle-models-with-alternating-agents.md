# The cycle models with alternating agents

Let $A$ and $B$ be two distinct agents and $p$ and $q$ two distinct atoms. For each even positive integer $n$, the [epistemic model](../../model.md) $C_n$ over the atoms $p$, $q$ and the agents $A$, $B$ has the $5n$ worlds $a_1, \dots, a_{5n}$, with indices read modulo $5n$, so that $a_{5n+1} = a_1$. Its accessibility relation $R_A$ relates each world to itself and, for $1 \le k \le 5n/2$, the worlds $a_{2k-1}$ and $a_{2k}$ to each other; its accessibility relation $R_B$ relates each world to itself and, for $1 \le k \le 5n/2$, the worlds $a_{2k}$ and $a_{2k+1}$ to each other. So the worlds form a cycle whose consecutive worlds are linked alternately by $A$ and by $B$:

$$
a_1 \overset{A}{\longleftrightarrow} a_2 \overset{B}{\longleftrightarrow} a_3 \overset{A}{\longleftrightarrow} \cdots \overset{B}{\longleftrightarrow} a_{5n-1} \overset{A}{\longleftrightarrow} a_{5n} \overset{B}{\longleftrightarrow} a_1 .
$$

The atom $p$ is true at every world except $a_1$ and $a_{2n+1}$, and the atom $q$ is true only at $a_{4n+1}$. The page assumes that $R_A$ and $R_B$ relate each world to itself.

## Remarks

The source's claims beyond the statement above. The source notes that in $C_n$ the relations $\xrightarrow{A}$ and $\xrightarrow{B}$ are equivalence relations, that $(\xrightarrow{A})^*$ coincides with $\xrightarrow{A}$, and that $(\xrightarrow{A} \cup \xrightarrow{B})^*$ relates every pair of points (p. 141). The source's figure draws no arrow from a point to itself (p. 111); the page adds that $R_A$ and $R_B$ relate each world to itself.

## Depends on

- [Epistemic models](../../model.md)

## Proof depends on

None.

## Sources

- A. Baltag, L. S. Moss and S. Solecki, "Logics for Epistemic Actions: Completeness, Decidability, Expressivity", *Logics* 1(2):97–147, 2023, [doi:10.3390/logics1020006](https://doi.org/10.3390/logics1020006), which its authors intended as the journal version of their TARK 1998 paper; read in the publisher's open-access PDF as revised on 27 June 2023, whose result and page numbers are used: Section 3.2, pp. 111–112, the models $C_n$; Section 6.2.2, p. 141, their relations.
