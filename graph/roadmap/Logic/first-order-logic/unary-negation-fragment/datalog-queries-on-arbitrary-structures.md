# Constant-free Datalog queries on arbitrary structures

An *atom* is an expression $P(x_1, \dots, x_k)$, where $P$ is a $k$-ary relation symbol, $k \ge 0$, and $x_1, \dots, x_k$ are variables indexed by natural numbers. A *rule* $\rho$ is an expression

$$
P\bar x \leftarrow Q_1 \bar y_1, \dots, Q_m \bar y_m
$$

of atoms $P\bar x, Q_1 \bar y_1, \dots, Q_m \bar y_m$, in which a variable may occur several times and the variables of $\bar x$ need not occur in $\bar y_1, \dots, \bar y_m$; $P\bar x$ is its head and $Q_1 \bar y_1, \dots, Q_m \bar y_m$ its body. A *constant-free Datalog program* $\Pi$ is a finite set of rules. The relation symbols that occur in the head of a rule of $\Pi$ are its *intensional symbols* (IDBs), and the other relation symbols occurring in $\Pi$ are its *extensional symbols* (EDBs).

Let $\mathcal A$ be a structure, with universe $A$ finite or infinite and possibly empty, whose vocabulary contains every EDB of $\Pi$ and no IDB of $\Pi$, and fix an order $\rho_1, \dots, \rho_n$ of the rules of $\Pi$. The *computation of $\Pi$ over $\mathcal A$* defines, for every $k$-ary IDB $R$ and every $i \ge 0$, a relation $R^{\Pi, \mathcal A}_i \subseteq A^k$. Let $R^{\Pi, \mathcal A}_0 = \emptyset$ for every IDB $R$. At stage $i \ge 1$ take the rule $\rho = \rho_j$ with $j \equiv i \pmod n$, say $\rho = P\bar x \leftarrow Q_1 \bar y_1, \dots, Q_m \bar y_m$. Tuples $\bar a, \bar b_1, \dots, \bar b_m$ of elements of $A$, of the lengths of $\bar x, \bar y_1, \dots, \bar y_m$, are an *instantiation of $\rho$ at stage $i$* when positions that hold the same variable in $\rho$ hold the same element, and, for $1 \le r \le m$, $\bar b_r \in Q_r^{\mathcal A}$ if $Q_r$ is an EDB and $\bar b_r \in (Q_r)^{\Pi, \mathcal A}_{i-1}$ if $Q_r$ is an IDB. Then

$$
P^{\Pi, \mathcal A}_i = P^{\Pi, \mathcal A}_{i-1} \cup \{\bar a : \text{there are } \bar b_1, \dots, \bar b_m \text{ such that } \bar a, \bar b_1, \dots, \bar b_m \text{ is an instantiation of } \rho \text{ at stage } i\},
$$

and $R^{\Pi, \mathcal A}_i = R^{\Pi, \mathcal A}_{i-1}$ for every IDB $R \neq P$. Finally $R^{\Pi, \mathcal A}_\infty = \bigcup_{i \ge 0} R^{\Pi, \mathcal A}_i$.

A *constant-free Datalog query* over a relational vocabulary $\sigma$ is a pair $q = (\Pi, R)$ of a constant-free Datalog program $\Pi$ whose EDBs are in $\sigma$ and whose IDBs are not, and an IDB $R$ of $\Pi$. Its answer on a $\sigma$-structure $\mathcal A$, for the fixed rule order, is $q(\mathcal A) = R^{\Pi, \mathcal A}_\infty$.

## Remarks

The source's claims beyond the statement above. Grohe and Schwandtner state that the order in which the rules are applied has no effect on the relations obtained, and that the relations $R^{\Pi, \mathcal A}_\infty$ are a fixed point of the computation: applying the rules again adds no tuple (p. 3). Grohe and Schwandtner define a datalog program as a set of datalog rules (p. 3). Arenas, Barceló, Libkin, Martens and Pieris define a Datalog query on a schema $\mathbf S$ as a pair $(\Pi, R)$ formed by a Datalog program $\Pi$, with its extensional relations in $\mathbf S$ and its intensional relations in a schema disjoint from $\mathbf S$, and an intensional relation $R$ of $\Pi$; their programs may contain constants and their databases are finite (Definition 35.15, p. 326; Definition 35.1, p. 320; Definitions 2.2 and 2.4, pp. 10–11).

## Sources

- M. Grohe and G. Schwandtner, "The Complexity of Datalog on Linear Orders", *Logical Methods in Computer Science* 5(1), Paper 4, 2009, pp. 1–21, doi:[10.2168/LMCS-5(1:4)2009](https://doi.org/10.2168/LMCS-5(1:4)2009); read in [arXiv:0902.1179v2](https://arxiv.org/abs/0902.1179v2), whose header carries the journal's volume, page range and publication date and whose page numbers are used: Section 2.1, pp. 2–3 (atoms, rules, programs, structures and the computation of a program).
- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Definition 35.15 (p. 326).
