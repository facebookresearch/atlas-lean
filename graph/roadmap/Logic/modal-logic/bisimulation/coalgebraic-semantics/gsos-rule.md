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

**Example (parallel composition).** Let $A$ be the set of
[CCS labels](../../../../ComputerScience/process-calculi/calculus-of-communicating-systems/label.md)
over a finite set $N$ of names, and let $\mid$ be an operator of arity $2$, written between its arguments. For
distinct variables $x_1, x_2, y, z$, take the rules

$$
\frac{x_1 \xrightarrow{a} y}{x_1 \mid x_2 \xrightarrow{a} y \mid x_2} \qquad
\frac{x_2 \xrightarrow{a} y}{x_1 \mid x_2 \xrightarrow{a} x_1 \mid y} \qquad
\frac{x_1 \xrightarrow{b} y \quad x_2 \xrightarrow{c} z}{x_1 \mid x_2 \xrightarrow{\tau} y \mid z}
$$

for all $a \in A$ and all
[complementary labels](../../../../ComputerScience/process-calculi/calculus-of-communicating-systems/complementary.md)
$b, c \in A$. These are GSOS rules without negative premises. They form an image finite set: for each label
$a \ne \tau$ two of them have $a$ in the conclusion, and $2\lvert N\rvert + 2$ of them have $\tau$. For CCS processes
$P$ and $Q$, the transitions of $P \mid Q$ in the
[CCS transition relation with communication](../../../../ComputerScience/process-calculi/calculus-of-communicating-systems/communication-step.md)
are exactly those obtained from these rules by putting $P$ for $x_1$, $Q$ for $x_2$ and, for $y$ and $z$, processes
that make the premises true.

## Expansion

What remains is to check the rule format and the definition of an image finite set of rules against the source below.

## Depends on

- [Term monad of a signature](term-monad-of-a-signature.md)
- [CCS labels](../../../../ComputerScience/process-calculi/calculus-of-communicating-systems/label.md), for the actions in the example
- [Complementary labels](../../../../ComputerScience/process-calculi/calculus-of-communicating-systems/complementary.md), for the rules with two premises in the example
- [CCS transition relation with communication](../../../../ComputerScience/process-calculi/calculus-of-communicating-systems/communication-step.md), for the example

## Proof depends on

- [Transitions of a parallel composition](../../../../ComputerScience/process-calculi/calculus-of-communicating-systems/communication-parallel-step-iff.md), for the transitions of $P \mid Q$ in the example

## Sources

- D. Turi and G. Plotkin, "Towards a mathematical operational semantics", LICS 1997, 280–291,
  [doi:10.1109/LICS.1997.614955](https://doi.org/10.1109/LICS.1997.614955), Section 1, format (3) and the image finite sets of
  rules (not read; unverified). The condition $m^a_i \ge 1$ is defined here.
