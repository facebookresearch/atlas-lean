# Realizable fairness preserves linear-time safety

In a transition system with no terminal states, let every state reachable from an initial state begin a fair path for an LTL fairness assumption, a conjunction of unconditional, strong and weak constraints over propositional state tests. Then restricting to fair initial paths leaves every linear-time safety judgment unchanged: all initial paths have traces in a safety property exactly when all fair initial paths do.

## Idea

Fairness can rule out a run that postpones progress forever. It cannot repair a finite bad prefix when the state after that prefix still has a fair continuation: splicing the prefix onto the continuation gives a fair run with the same bad prefix, since finitely many first states change neither "infinitely often" nor "from some point on". Both hypotheses matter. In the examples below an initial state $s_0$ has a self-loop and a step to $s_1$, which has a self-loop; $b$ holds only at $s_1$, and the safety property is "$b$ never holds".

- **Realizability.** Let $a$ hold only at $s_0$. Under $\mathbf G\mathbf F a$ the only fair initial path is $s_0s_0s_0\dots$, which is safe, but $s_0s_1s_1\dots$ is not: the reachable state $s_1$ begins no fair path.
- **Fairness constraints only.** Let no atom hold at $s_0$. The formula $\neg b\Rightarrow\mathbf G\neg b$ holds on a path from each state, yet it too admits only the safe initial path; it is no conjunction of fairness constraints, and prefixing $s_0$ to $s_1s_1\dots$ makes it false.

At the extreme, $\mathbf G\mathbf F\,\mathit{false}$ declares every run unfair and makes every universal specification vacuously true.

## Statements

- [Realizable fairness preserves linear-time safety](realizable-safety.md)
- [Fair initial paths and fair LTL satisfaction](fair-satisfaction.md)
- [Fair LTL satisfaction reduces to ordinary LTL implication](reduction.md)
