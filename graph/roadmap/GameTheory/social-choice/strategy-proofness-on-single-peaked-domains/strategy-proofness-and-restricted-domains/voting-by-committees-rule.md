# Voting by committees

Voting by committees selects a set of objects one object at a time: each object enters the chosen set exactly when the voters who regard it as good form a winning coalition of that object's committee.

**Setting.** Let $N=\{1,\dots,n\}$ be voters and $K$ a finite nonempty set of objects; alternatives are subsets of $K$. A linear order $\succ_i$ on $2^K$ is *separable* if for every $S\subseteq K$ and $x\notin S$,

$$
S\cup\{x\}\succ_i S\iff \{x\}\succ_i\emptyset .
$$

The set of *good* objects of $\succ_i$ is $G(\succ_i)=\{x\in K : \{x\}\succ_i\emptyset\}$, which is also the $\succ_i$-best subset.

**Definition (committee, voting by committees).** A *committee* for object $x$ is a nonempty family $\mathcal W_x\subseteq 2^N$ that is upward closed and satisfies $\emptyset\notin\mathcal W_x$. Given committees $(\mathcal W_x)_{x\in K}$, *voting by committees* is the rule

$$
f(\succ_1,\dots,\succ_n)=\{x\in K : \{i\in N : x\in G(\succ_i)\}\in\mathcal W_x\}.
$$

Approval-quota rules, where $x$ is chosen when at least $q_x$ voters find it good with $1\le q_x\le n$, are the anonymous instances.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Barberà, Sonnenschein and Zhou (1991), Voting by committees, Econometrica 59, 595-609](https://doi.org/10.2307/2938220)
