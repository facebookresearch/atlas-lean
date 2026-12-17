# The labelled ground-rule family used in rigid reachability

Fix the two finite tree automata $A_{\mathrm{mv}},A_{\mathrm{id}}$, with their rule sets $R_{\mathrm{mv}},R_{\mathrm{id}}$ and single final-state constants $q_{\mathrm{mv}},q_{\mathrm{id}}$, and the ground systems $\Pi_1,\Pi_2$ of Ganzinger, Jacquemard and Veanes, Lemma 1. Their automata share just one binary symbol, written $\bullet$. A label $(j)$ on a term, signature or rule set replaces every constant $c$ by $c^{(j)}$ and leaves symbols of positive arity unchanged. Write $\Sigma^{(j,k)}$ for the ground rules $c^{(j)}\to c^{(k)}$ for constants of $\Sigma$, and $\Pi^{(j,k)}$ for the rules $l^{(j)}\to r^{(k)}$ for $l\to r$ in $\Pi$.

Form the fixed ground rule set

$$
\begin{aligned}
 R_u={}&R_{\mathrm{mv}}^{(0)}\cup R_{\mathrm{mv}}^{(2)}\cup\Sigma_{\mathrm{mv}}^{(0,1)}\cup\Sigma_{\mathrm{mv}}^{(2,1)}\cup R_{\mathrm{id}}^{(4)}\cup R_{\mathrm{id}}^{(6)}\\
 &{}\cup\Sigma_{\mathrm{id}}^{(4,3)}\cup\Sigma_{\mathrm{id}}^{(6,3)}\cup\Sigma_{\mathrm{id}}^{(4,5)}\cup\Pi_1^{(0,5)}\cup\Sigma_{\mathrm{id}}^{(6,7)}\cup\Pi_2^{(2,7)}.
\end{aligned}
$$

For an input ground term $u\in T_{\Sigma_{\mathrm{id}}}$, use a fresh symbol $f_u$ of arity twelve, fixed for the entire family (the subscript is the source’s name, not a dependence on the input). Set

$$s(u)=f_u(x_0,x_2,x_0,x_2,y_4,y_6,y_4,y_6,y_4,x_0,y_6,u^{(7)}\bullet x_2),$$

$$t=f_u(q_{\mathrm{mv}}^{(0)},q_{\mathrm{mv}}^{(2)},x_1,x_1,q_{\mathrm{id}}^{(4)},q_{\mathrm{id}}^{(6)},y_3,y_3,y_5,y_5,y_7,y_7).$$

The instance is the single [rigid reachability constraint](rigid-reachability-problems.md) $(R_u,s(u),t)$. For the input term $u=t_{id}$, write $s_{t_{id}}=s(u)$. This defines the input family; it does not assert from the definition that solvability is undecidable.

## Depends on


- [Rigid reachability with a single grounding substitution](rigid-reachability-problems.md).
- The two fixed ranked automata and two ground systems of Lemma 1 in the source, including their constant signatures and final states. They are construction parameters, not arbitrary interchangeable automata in the undecidability result.
- [Finite bottom-up tree automata](bottom-up-tree-automaton.md)

## Proof depends on

None.

## Expansion

The fixed construction parameters still require the effective construction of the two automata and two ground rewrite systems, together with the proof that deciding their shifted-pairing condition is undecidable (Lemma 1). Figure 1 sketches how the systems check a computation, but §3 cites Gurevich and Veanes for the lemma itself. Given those parameters, [constant relabelling](constant-labels-preserve-reductions.md), [constraint decomposition](labelled-constraint-decomposition.md), and [the solvability equivalence](labelled-constraint-solvability.md) cover Lemmas 2–4.

## Sources

- H. Ganzinger, F. Jacquemard and M. Veanes, [“Rigid reachability”](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/98ASIAN.pdf), ASIAN 1998, §§3–4 of the authors’ copy, Lemma 1, §§3.1–3.2 and equation (1), then equation (6) and Lemma 5. A numeral in parentheses on a term renames constants only, not its other function symbols.
