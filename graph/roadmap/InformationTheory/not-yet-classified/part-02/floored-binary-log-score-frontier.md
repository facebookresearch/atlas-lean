# When a floor in the binary log score rewards reporting certainty

Let the positive outcome have chance $p\le1/2$. Score a report by the log probability it
assigned to the realized outcome, flooring that probability at $a$ with $0\lt a\le p$.
The best possible mean score is the larger of the honest score and $p\log a$, the score
of reporting zero. Honesty is optimal exactly when $\log a$ is at most
$\log p+(1-p)\log(1-p)/p$. On a fair coin this says $a\le1/4$, even though both honest
outcome probabilities are one half. No interior report different from the truth can beat
both the truthful and the all-negative forecasts.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, p. 255 (log loss in sequential prediction). Proved here: the global comparison for a floored score and its fair-coin threshold. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
