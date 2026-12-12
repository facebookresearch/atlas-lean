# Top-trading envy-cycle elimination, one step

Let agents have costs $c_i$ on the sets of
chores. A state is a list of the chores still to give out and a partial allocation $A$. In one
step, if no agent is a sink of the envy graph, the bundles are swapped along a top-trading envy
cycle $C$, giving $A^C$, with the same list; otherwise the first chore of the list, unassigned in
$A$, is given to a sink, and the list loses that chore.

## Sources

- introduced here, for Algorithm 2 of U. Bhaskar, A. R. Sricharan and R. Vaish, *On approximate envy-freeness for indivisible chores and mixed resources*, APPROX/RANDOM 2021, LIPIcs 207, 1:1–1:23, Section 5.1 (the published version, open access, the version read), which is stated there for valuations $v_i$, here $v_i = -c_i$.
