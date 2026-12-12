# The copy translation preserves assignments after reassembly

After choosing a conjunction of positive regular memberships, the straight-line constraints can be translated to a formula on copies with no concatenation atoms. An original assignment satisfies the constraint exactly when it is the reassembly of a satisfying copy assignment.

Fix a finite alphabet $\Sigma$ and a straight-line relational constraint with one regular test $P_x(x)$ for each variable $x$ (use $\Sigma^*$ for a variable without a test). Use the copy counts $d_x$ in input-before-output order. The translated condition for a source variable uses no relational atom; for concatenation it is the conjunction of identity atoms between the selected input and output copies; for $y=R(x)$ it is the disjunction over accepting boundary-state chains of $R$ of the conjunction $\bigwedge_{i=1}^{d_x} R_{[p_{i-1},p_i]}(x(i),y(i))$, where $d_x=d_y$. For every variable impose the separately split regular test from $P_x$, a disjunction over its accepting boundary-state chains. The full translation conjoins these local conditions, without distributing the disjunctions.

For any initial segment of the variable order let $\varphi_0$ consist of the defining assignments and regular tests for the variables in the segment, and $\varphi'_0$ of their translated conditions. For every assignment $\iota$ on that segment, $\iota$ satisfies $\varphi_0$ if and only if there exists an assignment $\eta$ satisfying $\varphi'_0$ with $\iota(x)=\eta(x(1))\cdots\eta(x(d_x))$ for every variable in the segment. The condition holds for the empty segment with its empty assignment. In the forward induction the earlier pieces are already fixed: a concatenation determines the new pieces and a transducer run can be cut against the already fixed input pieces. The regular run can then be cut against the resulting output pieces. In the reverse direction gluing the subruns and reading the identity equalities recovers the original constraints. Taking the whole order gives equisatisfiability, and the claim does not require a bijection of assignments or force the relation $R$ to be functional.

## Depends on

- [Straight-line string constraints](../straight-line-string-constraints.md)
- [Copy counts and dimension of a straight-line constraint](copy-counts-and-dimension.md)
- [Copy variables for eliminating concatenation](copy-decomposition.md)

## Proof depends on

- [Splitting an accepting transducer run at input cuts](splitting-transducer-runs.md)
- [Splitting an accepting automaton run along word pieces](splitting-nfa-runs.md)

## Sources

- A. W. Lin and P. Barceló, “String solving with word equations and transducers: towards a logic for analysing mutation XSS”, POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1): Section 4.2.1, Step 2, Lemmas 7–8 and the full proof of Lemma 8 in the appendix.
