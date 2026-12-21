# Where q stays reachable after announcing p in the cycle models

For every even positive integer $n$, the [epistemic formula](../../formula.md) $\neg[p!]C_{\{A,B\}}\neg q$ holds in the [cycle model $C_n$](cycle-models-with-alternating-agents.md) exactly at the worlds $a_i$ with $2n + 2 \le i \le 5n$, under [satisfaction](../../sat.md) of epistemic formulas, where $\neg$ is [negation](../../not.md). In particular it fails at $a_{n+1}$ and holds at $a_{3n+1}$.

The page assumes that the source's public announcement $[\mathit{Pub}\ p]$ is the announcement $[p!]$ of epistemic formulas, whose satisfaction relativizes to the worlds where $p$ holds, and that $\Box^*_{A,B}$ is $C_{\{A,B\}}$.

## Remarks

The source's claims beyond the statement above. The source writes the formula in the diamond form $\langle \mathit{Pub}\ p\rangle\Diamond^*_{A,B}q$, gives its unabbreviated form, and evaluates it in each $C_n$ through the update product $D_n$ of $C_n$ with the action signature of public announcements (p. 112). It explains the result by paths: once $a_1$ and $a_{2n+1}$, the worlds where $p$ fails, are deleted, no path leads from $a_{n+1}$ to $a_{4n+1}$, while one still leads from $a_{3n+1}$ to $a_{4n+1}$ (p. 112). The page adds the reading of $[\mathit{Pub}\ p]$ as $[p!]$ and of $\Box^*_{A,B}$ as $C_{\{A,B\}}$.

## Depends on

- [The cycle models with alternating agents](cycle-models-with-alternating-agents.md)
- [Epistemic formulas](../../formula.md)
- [Negation of epistemic formulas](../../not.md)
- [Satisfaction in an epistemic model](../../sat.md)

## Proof depends on

None.

## Sources

- A. Baltag, L. S. Moss and S. Solecki, "Logics for Epistemic Actions: Completeness, Decidability, Expressivity", *Logics* 1(2):97–147, 2023, [doi:10.3390/logics1020006](https://doi.org/10.3390/logics1020006), which its authors intended as the journal version of their TARK 1998 paper; read in the publisher's open-access PDF as revised on 27 June 2023, whose result and page numbers are used: Section 3.2, p. 112, the evaluation of the sentence in $C_n$.
