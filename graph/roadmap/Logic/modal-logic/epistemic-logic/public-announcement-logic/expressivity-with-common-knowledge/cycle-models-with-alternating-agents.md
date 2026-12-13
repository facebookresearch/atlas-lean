# The cycle models with alternating agents

Let $A$ and $B$ be two distinct agents and $p$ and $q$ two distinct atoms. For each even positive integer $n$, the [epistemic model](../../model.md) $C_n$ over the atoms $p$, $q$ and the agents $A$, $B$ has the $5n$ worlds $a_1, \dots, a_{5n}$, with indices read modulo $5n$, so that $a_{5n+1} = a_1$. Its accessibility relation $R_A$ relates each world to itself and, for $1 \le k \le 5n/2$, the worlds $a_{2k-1}$ and $a_{2k}$ to each other; its accessibility relation $R_B$ relates each world to itself and, for $1 \le k \le 5n/2$, the worlds $a_{2k}$ and $a_{2k+1}$ to each other. So the worlds form a cycle whose consecutive worlds are linked alternately by $A$ and by $B$:

$$
a_1 \overset{A}{\longleftrightarrow} a_2 \overset{B}{\longleftrightarrow} a_3 \overset{A}{\longleftrightarrow} \cdots \overset{B}{\longleftrightarrow} a_{5n-1} \overset{A}{\longleftrightarrow} a_{5n} \overset{B}{\longleftrightarrow} a_1 .
$$

The atom $p$ is true at every world except $a_1$ and $a_{2n+1}$, and the atom $q$ is true only at $a_{4n+1}$. The page assumes that $R_A$ and $R_B$ relate each world to itself.

## Remarks

The source states: "In our following examples, we will more specifically fix our set $\mathsf{AtSen}$ of atomic sentences to be a two-element set $\{p, q\}$, and fix the set $\mathcal A$ of agents to be the two-element set $\{A, B\}$. As a first example, we consider a family of state models $C_n$, one for each even positive numbers $n$. $C_n$ is a cycle of $5n$ points $a_1, \dots, a_{5n}$ arranged as follows:" (p. 111), followed by a figure that links $a_1$ and $a_2$ by an arrow in both directions labelled $A$, $a_2$ and $a_3$ by one labelled $B$, and $a_{5n-1}$ and $a_{5n}$ by $A$ and $a_{5n}$ and $a_1$ by $B$ (p. 111), and then "Since $n$ is even, for $1 \le i \le 5$, the connection is $a_{in-1} \overset{A}{\longleftrightarrow} a_{in} \overset{B}{\longleftrightarrow} a_{in+1}$ (We are taking subscripts modulo $5n$ here.) We also specify that $p$ is true at all points except $a_1$ and $a_{2n+1}$, and $q$ is true *only* at $a_{4n+1}$." (p. 112).

The source's claims beyond the statement above. "Note that $C_n$ does have the property that $\xrightarrow{A}$ and $\xrightarrow{B}$ are equivalence relations. In addition, $(\xrightarrow{A})^*$ is the same relation as $\xrightarrow{A}$." and "Finally, $(\xrightarrow{A} \cup \xrightarrow{B})^*$ is the universal relation." (p. 141).

The source's figure shows no arrow from a point to itself; the page adds that $R_A$ and $R_B$ relate each world to itself.

## Depends on

- [Epistemic models](../../model.md)

## Proof depends on

None.

## Sources

- A. Baltag, L. S. Moss and S. Solecki, "Logics for Epistemic Actions: Completeness, Decidability, Expressivity", *Logics* 1(2):97–147, 2023, [doi:10.3390/logics1020006](https://doi.org/10.3390/logics1020006), which its authors intended as the journal version of their TARK 1998 paper; read in the publisher's open-access PDF as revised on 27 June 2023, whose result and page numbers are used: Section 3.2, pp. 111–112, the models $C_n$; Section 6.2.2, p. 141, their relations.
