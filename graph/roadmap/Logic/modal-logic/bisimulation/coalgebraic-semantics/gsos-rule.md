# GSOS rule

Fix a finite set $A$ of actions, a countably infinite set of variables and a signature $\Sigma$ of operators with
finite arities. $TX$ is the set of [$\Sigma$-terms](term-monad-of-a-signature.md) over a set $X$. A
**GSOS rule** has the form

$$
\frac{\{x_i \xrightarrow{a} y^a_{ij}\}_{1 \le i \le n,\ a \in A_i,\ 1 \le j \le m^a_i} \qquad \{x_i \stackrel{b}{\nrightarrow}\}_{1 \le i \le n,\ b \in B_i}}{\sigma(x_1, \dots, x_n) \xrightarrow{c} t}
$$

where:

- $\sigma$ is an operator of arity $n$, $c \in A$, and $A_i, B_i \subseteq A$ are arbitrary subsets;
- $m^a_i \ge 1$ for $a \in A_i$, a convention adopted here: an action $a$ without a premise is left out of $A_i$;
- the variables $x_i$ and $y^a_{ij}$ are pairwise distinct, and $t$ is a term over them.

The positive premise $x_i \xrightarrow{a} y^a_{ij}$ says that the $i$-th argument can do $a$ and become
$y^a_{ij}$; the negative premise $x_i \stackrel{b}{\nrightarrow}$ says that it cannot do $b$. The conclusion says
that $\sigma(x_1, \dots, x_n)$ can then do $c$ and become $t$.

A set of GSOS rules is **image finite** if for each operator $\sigma$ and each action $c$ it contains finitely
many rules with $\sigma$ and $c$ in the conclusion.

## Expansion

A good expansion adds an example, the rules of parallel composition, and first checks the format against the source below.

## Depends on

- [Term monad of a signature](term-monad-of-a-signature.md)

## Sources

- D. Turi and G. Plotkin, "Towards a mathematical operational semantics", LICS 1997, 280–291,
  [doi:10.1109/LICS.1997.614955](https://doi.org/10.1109/LICS.1997.614955), Section 1, format (3) and the image finite sets of
  rules (not read; unverified). The condition $m^a_i \ge 1$ is defined here.
