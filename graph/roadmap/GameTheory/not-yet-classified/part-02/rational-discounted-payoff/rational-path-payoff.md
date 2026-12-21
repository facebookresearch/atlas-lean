# Rational dependence of a fixed strategy pair's expected payoff

Consider a finite set $S$ of states. Each state is assigned to Max or
Min, has an action type, and specifies a finitely supported real probability distribution
on successors for every action. Fix a deterministic stationary action choice for each player
at every state, using the owner's choice to form the transition matrix $P$. Let $r(s)$ be any
real state reward. For real parameters $t$ sufficiently close to $1$ from below, suppose every
continuation factor $d_t(s)$ lies in $[0,1)$ and equals $p_s(t)/q_s(t)$ for specified real
polynomials $p_s,q_s$, with $q_s(t)\ne 0$ there. Then there are real polynomials $N_s$ and a
single real polynomial $D$ such that throughout a left neighborhood of $1$, $D(t)\ne 0$ and
the expected discounted payoff from each $s$ is $N_s(t)/D(t)$. The expectation sums finite
path contributions over all stages: each transition contributes its probability and the
current state's continuation factor, and the terminal reward is scaled by one minus its
continuation factor. No assertion is made at $t=1$.

## Sources

- Gimbert and Zielonka, [arXiv:1006.1402v1](https://arxiv.org/pdf/1006.1402v1), 8 June 2010, §4, Lemma 4; *EPTCS* 25 (2010), 7–21. The paper also assumes the factors tend to one and the action sets are finite; neither is needed for this fixed-policy statement.
