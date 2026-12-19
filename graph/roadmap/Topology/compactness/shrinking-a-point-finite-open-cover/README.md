# Shrinking a point-finite open cover

Let $X$ be a normal space: any two disjoint closed sets have disjoint open neighbourhoods, but points need not be closed. Let $(U_i)_{i\in I}$ be an open cover of $X$ such that each point belongs to only finitely many members. There is an open cover $(V_i)_{i\in I}$ with $\overline{V_i}\subseteq U_i$ for every $i$, where the bar denotes closure in $X$.

## Idea

Consider a finite cover. The points missed by all members except $U_1$ form a closed set inside $U_1$. Normality separates this closed set from the complement of $U_1$, giving an open $V_1$ around it whose closure stays in $U_1$. Replacing $U_1$ by $V_1$ leaves a cover, so one can repeat the step for the other members.

## Statements

- [An open refinement whose closures still fit (`exists_iUnion_eq_closure_subset`)](an-open-refinement-whose-closures-still-fit.md)
