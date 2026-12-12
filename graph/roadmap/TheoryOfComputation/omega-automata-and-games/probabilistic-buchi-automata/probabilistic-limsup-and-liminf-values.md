# Limsup and liminf word values of a probabilistic weighted automaton

A probabilistic weighted automaton $A=(Q,\rho,\Sigma,\delta,\gamma)$ has finite state set $Q$, finite alphabet $\Sigma$, initial distribution $\rho$, one transition distribution $\delta(q,a)$ for each state and letter, and a rational weight $\gamma(q,a,q')$ for each transition. Fix an infinite input $w=a_0a_1\cdots$ and write $\mathbb P_w$ for its run measure. On a run $r=q_0q_1\cdots$, put $v_i=\gamma(q_i,a_i,q_{i+1})$. Choose one of the following run values:

$$
V_{\sup}(r)=\limsup_{i\to\infty}v_i,\qquad V_{\inf}(r)=\liminf_{i\to\infty}v_i.
$$

For either choice $V$, the **positive** word value and the **almost-sure** word value, respectively, are

$$
L^{>0}_{A,V}(w)=\sup\{t\in\mathbb R:\mathbb P_w(\{r:V(r)\ge t\})>0\},
$$

$$
L^{=1}_{A,V}(w)=\sup\{t\in\mathbb R:\mathbb P_w(\{r:V(r)\ge t\})=1\}.
$$

The comparison inside the event is non-strict in both definitions. It is the probability of that event, not the weight of an individual run, that is compared to zero or one.

## Depends on

- [Run measure on an infinite word](probabilistic-run-measure.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen and T. A. Henzinger, [“Probabilistic Weighted Automata”](https://doi.org/10.1007/978-3-642-04081-8_17), CONCUR 2009, §2, “Value functions” and “Probabilistic weighted automata”.
