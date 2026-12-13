# Subshifts over monoids and groups

Let $G$ be a monoid and $A$ a topological space. A multiplicative subshift consists of a set
$X\subseteq(G\to A)$, a proof that $X$ is closed in the product topology, and the invariance condition

$$\forall g\in G\ \forall x\in X,\quad \operatorname{mulShift}(g,x)\in X.$$

These are the `carrier`, `isClosed` and `mapsTo` fields of `SymbolicDynamics.FullShift.MulSubshift`.
The [translation shift](group-configurations.md) is $\operatorname{mulShift}(g,x)(h)=x(gh)$.

## Convention for cellular automata on groups

In the cellular-automaton results, $G$ is a countable group and $A$ is a finite nonempty discrete alphabet.
The left-action notation is $(gx)(h)=x(g^{-1}h)$. Invariance under every translation shift is therefore the same
as $gX\subseteq X$ for every $g$. Applying this also to $g^{-1}$ gives the equivalent condition $gX=X$.

Both the empty set and the full shift $A^G$ are subshifts; statements needing a nonempty subshift say so.
Subshifts over alphabets $A$ and $B$ have ambient spaces $A^G$ and $B^G$, respectively. Familiar examples are
the golden mean subshift over $\mathbb Z$, forbidding consecutive $1$s, and the Ledrappier subshift over
$\mathbb Z^2$, defined by $x(m,n)+x(m+1,n)+x(m,n+1)=0$ in $\mathbb Z/2\mathbb Z$.

## Sources

- The mathlib Community, `SymbolicDynamics.FullShift.MulSubshift`, [Mathlib/Dynamics/SymbolicDynamics/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/SymbolicDynamics/Basic.lean#L241-L275).
- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §2.6, for subshifts over groups and the examples.
