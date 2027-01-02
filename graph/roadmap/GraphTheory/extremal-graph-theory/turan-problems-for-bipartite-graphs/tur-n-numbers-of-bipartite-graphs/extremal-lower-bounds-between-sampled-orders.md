# Extremal lower bounds between sampled orders

Write $h$ for the binary entropy function, with logarithms to base two, and put $\kappa=\tfrac32-\tfrac34\log_2 3$, $A(\tau)=\kappa+\tau\log_2 3$ and $C(\tau)=2h(\tau)-1$. Let $\tau\in(0,1/2)$ and $\beta\in(0,1)$ satisfy $A(\tau)<\beta<C(\tau)$, and let $0<\delta<(\beta-A(\tau))/4$. Let $L_0\ge4$ be such that, for every $L\ge L_0$, $\eta(L)<\delta$ and $L+3\log_2\bigl(\binom L2+1\bigr)-\delta\binom L2<-1$, where $\eta(L)=O(\log_2 L/L)$ is the without-replacement correction defined in the document cited below. Let $s\ge2$ be an integer with $2^s\bigl(\beta-A(\tau)-2\delta\bigr)>1$, and let $H$ be the [pair-layer graph](pair-layer-graphs.md) of initial order $L_0$ and depth $s$. Fix $0<\varepsilon<\dfrac{C(\tau)-\beta}{2(1-\beta)}$ and put $N_m=\lceil 3\cdot2^{(1-\beta)m}\rceil$ for every natural $m$. If $\operatorname{ex}(N_m;H)\ge N_m^{3/2+\varepsilon}$ for every sufficiently large $m$, then $\operatorname{ex}(n;H)\ge 2^{-3/2-\varepsilon}n^{3/2+\varepsilon}$ for every sufficiently large natural $n$.

## Remarks

Erdős Problem #146 asks whether $\operatorname{ex}(n;H)\ll n^{2-1/r}$ for every bipartite $r$-degenerate graph $H$. Its record (T. F. Bloom, [Erdős Problem #146](https://www.erdosproblems.com/146), page last edited 31 August 2026, read 9 December 2026) states: "This was disproved by an internal model at OpenAI, which constructed a connected bipartite $2$-degenerate $H$ such that $\mathrm{ex}(n;H)\gg n^{3/2+c}$ for some constant $c>0$."

## Depends on

- [Extremal number for one forbidden graph](../../extremal-number-for-one-forbidden-graph.md)
- [Pair-layer graphs](pair-layer-graphs.md)

## Sources

- Claimed by OpenAI (unrefereed preprint): OpenAI, [*Ten Advances in Mathematics and Theoretical Computer Science*](https://cdn.openai.com/pdf/ten-proofs-oai.pdf), 2026 (not read; unverified).
- The only source given for this statement is OpenAI's published material (OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*), which we have not read; we have not checked the statement against a source.
