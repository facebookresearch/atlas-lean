# The parameterized synthesis problem

Fix a [logic](first-order-specifications.md) $L$ of the form $\mathrm{FO}[R]$ or
$\mathrm{FO}^2[R]$ and sets $N_{\mathrm{s}},N_{\mathrm{e}},N_{\mathrm{se}}\subseteq\mathbb N$,
where $0\in\mathbb N$. An input to
$\mathrm{Synth}(L,N_{\mathrm{s}},N_{\mathrm{e}},N_{\mathrm{se}})$ consists of a finite
alphabet $A=A_{\mathrm{s}}\uplus A_{\mathrm{e}}$ and an $L$-sentence $\varphi$ over $A$.

The answer is yes if and only if there exist a [population](process-executions.md)
$\mathbb P=(P_{\mathrm{s}},P_{\mathrm{e}},P_{\mathrm{se}})$ with

$$
(|P_{\mathrm{s}}|,|P_{\mathrm{e}}|,|P_{\mathrm{se}}|)\in
N_{\mathrm{s}}\times N_{\mathrm{e}}\times N_{\mathrm{se}}
$$

and a winning System strategy for that population. Winning means that **every** finite or
infinite $\mathbb P$-execution [compatible with the strategy and fair for it](fair-executions.md)
satisfies $\varphi$.

## Depends on

- [Processes, events and executions](process-executions.md)
- [First-order logic on processes and event positions](first-order-specifications.md)
- [Compatible and fair executions of a System strategy](fair-executions.md)

## Proof depends on

None.

## Sources

- ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
  (`915ba62653a1`, Synthesis), citing B. Bérard, B. Bollig, M. Lehaut and N. Sznajder,
  *Parameterized synthesis for fragments of first-order logic over data words*, FoSSaCS 2020,
  pp. 97–118, [arXiv:1910.14294v1](https://arxiv.org/abs/1910.14294v1), §§2–3 (not read; unverified).
