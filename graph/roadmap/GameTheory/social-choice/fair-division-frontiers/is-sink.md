# Sink of the envy graph

Let agents have costs $c_i$ on the sets of chores, and let $A$ be
a partial allocation with bundles $A_i$, where agent $i$ envies agent $k$ if
$c_i(A_k) < c_i(A_i)$. Agent $i$ is a sink if it envies nobody: $c_i(A_i) \le c_i(A_k)$ for every
agent $k$.

## Sources

- introduced here, for the sinks of U. Bhaskar, A. R. Sricharan and R. Vaish, *On approximate envy-freeness for indivisible chores and mixed resources*, APPROX/RANDOM 2021, LIPIcs 207, 1:1–1:23, Section 5.1, Algorithm 2 (the published version, open access, the version read), which are stated there for valuations $v_i$, here $v_i = -c_i$.
