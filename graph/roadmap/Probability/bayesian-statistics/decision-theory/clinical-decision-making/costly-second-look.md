# A second look after a finite signal

The option to pay for perfect information can be valuable after one sign and worthless after another. Price that option at the history where it is actually offered, then average over the histories.

**Theorem.** Let $S,Y,D$ be finite nonempty sets, $w_{sy}$ a joint probability mass for state $s$ and first sign $y$, and $L(s,a)$ a finite real terminal loss for each $a\in D$. Put $t_y=\sum_s w_{sy}$. At every history with $t_y>0$, the observer sees $y$ and may stop or buy exactly one further observation at fixed cost $d\ge0$. It reveals $s$ perfectly without changing it or the available actions or losses. All history-dependent choices are admissible: the stop action may depend on $y$, the buy decision only on $y$, and the final action after purchase on $(y,s)$.

With $p_y(s)=w_{sy}/t_y$, put $m_y=\min_a\sum_s p_y(s)L(s,a)$ and $v_y=\sum_s p_y(s)\min_a L(s,a)$, taking minima over $D$. Before the first sign, excluding any price for that sign, the least expected loss is

$$
\sum_{y:t_y>0}t_y\min\{m_y,\ d+v_y\}.
$$

## Depends on

- [Informed value for a finite observation](../value-of-information-for-finite-decisions/informed-value.md)

## Proof depends on

- [Informed value for a finite observation](../value-of-information-for-finite-decisions/informed-value.md)

## Informally uses

- [Break-even price of a finite signal](break-even-price.md): the proof compares the fee with the gross saving at each sign; the Lean obtains the values $t_y m_y$ and $t_y(d+v_y)$ directly from posterior-risk minimizers instead.

## Sources

- Poole and Mackworth, *Artificial Intelligence: Foundations of Computational Agents*, 2nd ed. (2017), [§9.3, Example 9.12 and §§9.3.2–3, policies and decision-network elimination](https://www.cs.ubc.ca/~poole/aibook/2e/html2e/ArtInt2e.Ch9.S3.html), and [§9.4, Examples 9.22–23, paid observation and perfect information](https://www.cs.ubc.ca/~poole/aibook/2e/html2e/ArtInt2e.Ch9.S4.html). The formula specializes the finite decision tree to a single optional perfect follow-up.
