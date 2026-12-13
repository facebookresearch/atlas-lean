# Deterministic 3-counter machines

A deterministic 3-counter machine has registers $\mathsf{a}$, $\mathsf{b}$, $\mathsf{c}$ holding natural numbers, finitely many states, and instructions that increment a register or test it for zero and decrement it.

A *3-counter machine* $\mathcal{M}$ has three registers $\mathsf{a}$, $\mathsf{b}$ and $\mathsf{c}$, whose values are natural numbers, a finite set $Q$ of states, a state $q_S \in Q$, and a finite set of instructions of the two forms below, where $r \in \{\mathsf{a}, \mathsf{b}, \mathsf{c}\}$ and $p, q, q_0, q_1 \in Q$:

- $\mathrm{inc}(p, r, q)$: in state $p$, increase register $r$ by $1$ and move to state $q$;
- $\mathrm{jzdec}(p, r, q_0, q_1)$: in state $p$, if register $r$ holds $0$, move to state $q_0$; otherwise decrease $r$ by $1$ and move to state $q_1$.

$\mathcal{M}$ is *deterministic* when for each state $p$ at most one instruction has $p$ as its first parameter and exactly one state, the *final state* $q_F$, has none.

A *configuration* is a tuple $\langle q, a, b, c \rangle$ with $q \in Q$ and $a, b, c \in \mathbb{N}$, the values of $\mathsf{a}$, $\mathsf{b}$ and $\mathsf{c}$. For a deterministic machine, a configuration whose state $q$ is not $q_F$ has one *successor*, obtained by applying the instruction with first parameter $q$. The *run* from a configuration $\kappa_0$ is the sequence $\kappa_0, \kappa_1, \ldots$ in which each $\kappa_{i+1}$ is the successor of $\kappa_i$, ending at the first configuration with state $q_F$ if there is one. $\mathcal{M}$ *can perform $k$ steps* from $\kappa_0$ when this run has configurations $\kappa_0, \ldots, \kappa_k$.

The *starting configuration* on input $x \in \mathbb{N}$ is $\langle q_S, x, 0, 0 \rangle$. $\mathcal{M}$ *halts* on $x$ when the run from it reaches a configuration with state $q_F$, and *runs forever* on $x$ otherwise. $\mathcal{M}$ *computes* the partial function $f : \mathbb{N} \rightharpoonup \mathbb{N}$ such that $f(x)$ is defined if and only if $\mathcal{M}$ halts on $x$, and is then the value of $\mathsf{a}$ in the halting configuration.

## Depends on

None.

## Proof depends on

None.

## Remarks

"In what follows, we consider only deterministic counter machines, that is, for each state $p$ there exists no more than one instruction with this $p$ as the first parameter. Moreover, there is a unique state for which there is no such instruction, and this state is called the final one and denoted by $q_F$. The machine halts once it reaches $q_F$." (Section 3.1, p. 8). The source calls these machines Minsky machines, after M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of Mathematics* 74(3):437–455, 1961.

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 3.1, pp. 8–9.
