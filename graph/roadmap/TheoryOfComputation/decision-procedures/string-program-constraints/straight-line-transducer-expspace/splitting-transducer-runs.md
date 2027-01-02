# Splitting an accepting transducer run at input cuts

A fixed decomposition of the input of an accepted pair can be realized by consecutive subruns, with compatible states and a corresponding decomposition of the output. The output cuts are existential and need not be unique.

Let $T$ be a two-tape finite transducer over a finite alphabet $\Sigma$, with an initial state and a set of final states, whose transitions are labelled by pairs from $(\Sigma\cup\{\varepsilon\})^2$. A label $\varepsilon$ on one tape contributes no letter on that tape. A transducer with longer explicitly written word labels can first be put in this form by replacing each transition by a path with fresh intermediate states that spells its two labels. A path starts in the initial state to accept and ends in a final state, and spells a pair by concatenating its labels on the two tapes separately. For states $p,q$ of $T$, let $T_{[p,q]}$ denote the same transitions with initial state $p$ and sole final state $q$.

Fix $k\ge 1$, words $u_1,\ldots,u_k\in\Sigma^*$, and a word $v\in\Sigma^*$. The pair $(u_1\cdots u_k,v)$ is accepted by $T$ if and only if there exist states $p_0,\ldots,p_k$, with $p_0$ initial and $p_k$ final, and words $v_1,\ldots,v_k$ with $v=v_1\cdots v_k$ such that each $(u_i,v_i)$ is accepted by $T_{[p_{i-1},p_i]}$. For a prescribed accepting path, choose nondecreasing cut positions at the input prefix lengths, taking the first cut at the beginning and the last at the end of the path. A run with an input-empty move can place that move on either side of a cut at that prefix length, provided the subruns together use the whole path. An empty piece can have a subrun of length zero or, for empty input, one with input-empty transitions. In particular this includes a wholly empty input and permits nonempty output with no input letters consumed. Conversely the subruns concatenate because their adjacent endpoints agree. This argument uses no functionality hypothesis and imposes no length matching on the two tapes.

## Depends on

- [Rational relations and transducers](../../../automata-and-formal-languages/regular-languages-and-finite-automata/rational-relations-and-transductions/part-01/rational-relations-and-transducers.md)

## Proof depends on

None.

## Sources

- A. W. Lin and P. Barceló, “String solving with word equations and transducers: towards a logic for analysing mutation XSS”, POPL 2016, pp. 123–136, doi:[10.1145/2837614.2837641](https://doi.org/10.1145/2837614.2837641), [full version arXiv:1511.01633v1](https://arxiv.org/abs/1511.01633v1): Section 2, transducers and rational relations; Section 4.2.1, Step 2, the second inductive case; appendix proof of Lemma 8 (splitting the transducer run, including an input-empty move).
