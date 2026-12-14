# Hausdorff gauge measure

The metric measure on $\mathbb C$ obtained by taking the supremum
of the infimal total costs of countable covers with diameter at most $\varepsilon$, for
$\varepsilon>0$. The cost of a nonempty cover set of extended diameter $r$ is
`ENNReal.ofReal (h r.toReal)`; empty sets cost zero. For finite $r$ this takes the real gauge
value at that radius and embeds it, clipping negative values to zero. The total extension
uses `⊤.toReal = 0`, so the infinite-radius cost is `ENNReal.ofReal (h 0)`.
This construction does not require `IsSLEGauge h`. See OpenAI, `SLELowerPositivity.lean`,
lines 62–66.
