# One-turn Bellman response with fixed bank payoffs

For a generalized Pig die with $n$ positive-score faces, fix a real table $b$ of bank payoffs
at remaining deficits and a real argument $y$, the opponent's continuation after a bust. At
deficit zero the current player has reached or passed the target and receives one. At a positive
deficit $g$, rolling gives $1-y$ on a bust and on face $j+1$ reduces the deficit to
$\max(0,g-j-1)$. The player then sees the score and can bank or roll again. The response is the
expected rolling payoff when the Boolean flag is false (the compulsory opening roll), or its
maximum with $b(g)$ when the flag is true. This recursion also defines a real extension outside
the probability interval. At fixed public scores $b(i)$ is the current player's continuation
if banking leaves $i$ points to go: one minus the opponent's continuation after that credit.

## Sources

- Crocce and Mordecki, [author PDF](https://www.cmat.edu.uy/~mordecki/articles/48.pdf), *Journal of Dynamics and Games* 5(4), October 2018, §2.6, (1)–(2), p. 335; §3.2, pp. 336–337.
