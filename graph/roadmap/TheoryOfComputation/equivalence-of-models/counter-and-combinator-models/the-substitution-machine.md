# The substitution machine

The *substitution machine* evaluates a
[compiled term](programs-the-compiled-form-of-weak-call-by-value-terms.md) with two stacks of
programs: a task stack $T$ of the programs still to run and a value stack $V$ of the programs
already evaluated. Its states are pairs $(T, V)$, and it steps by

$$(\mathsf{lam} :: P) :: T,\ V \ \succ\ P' ::_{\mathrm{tc}} T,\ Q :: V \qquad \text{if}\
\varphi P = (Q, P'),$$

$$(\mathsf{app} :: P) :: T,\ Q :: R :: V \ \succ\ R^0_{\mathsf{lam} :: Q \mathbin{+\!\!+}
[\mathsf{ret}]} :: P ::_{\mathrm{tc}} T,\ V,$$

where the tail call $P ::_{\mathrm{tc}} T$ is $T$ when $P$ is empty and $P :: T$ otherwise.
The first rule moves the body of an abstraction to the value stack; the second applies the two
topmost values to each other, instantiating the body $R$ below the top with the topmost value
$Q$ as its argument and pushing the result as a new task. Dropping the tail call would let empty return-tasks pile up on the task stack and
break the state-size bound. The initial state of a term $s$ is $\tau_s := ([\gamma s], [])$.

The size of a stack is the sum of the sizes of its programs, and the size of a state is
$\lVert (T, V) \rVert = \lVert T \rVert + \lVert V \rVert$. Writing $\succ^k$ for a run of $k$
steps and $\succ^*_m$ for a run whose largest state has size $m$ lets the two measures of a run
be stated separately.

## Depends on

- [Programs: the compiled form of weak call-by-value terms](programs-the-compiled-form-of-weak-call-by-value-terms.md)

## Proof depends on

Definitions only; no proof prerequisites.

## Sources

- Yannick Forster, Fabian Kunze and Marc Roth, "The Weak Call-by-Value λ-Calculus Is Reasonable for Both Time and Space", Proceedings of the ACM on Programming Languages 4 (POPL), Article 27, 2020: Section 3.1 with Figure 1 (the substitution machine, its reduction rules, the tail
  call and the size of a state). In arXiv:1902.07515v1 this is Section 3.1 with Figure 1.
