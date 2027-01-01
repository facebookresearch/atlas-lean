# Processes, events and executions

Let $A=A_{\mathrm{s}}\uplus A_{\mathrm{e}}$ be a finite alphabet, split between System and
Environment. A population $\mathbb P=(P_{\mathrm{s}},P_{\mathrm{e}},P_{\mathrm{se}})$ consists
of three pairwise disjoint finite sets of processes: those controlled by System alone, by
Environment alone and by both players, respectively. Processes of the third kind are called
*mixed*.

An event records an action and the identity of the process that performs it. The two sets of
events are

$$
E_{\mathrm{s}}=A_{\mathrm{s}}\times(P_{\mathrm{s}}\cup P_{\mathrm{se}}),\qquad
E_{\mathrm{e}}=A_{\mathrm{e}}\times(P_{\mathrm{e}}\cup P_{\mathrm{se}}).
$$

A *$\mathbb P$-execution* is a finite word or an infinite sequence over
$E_{\mathrm{s}}\cup E_{\mathrm{e}}$. Its data values are the process identities.

## Depends on

None.

## Proof depends on

None.

## Sources

- ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
  (`915ba62653a1`, Executions), citing B. Bérard, B. Bollig, M. Lehaut and N. Sznajder,
  *Parameterized synthesis for fragments of first-order logic over data words*, FoSSaCS 2020,
  pp. 97–118, [arXiv:1910.14294v1](https://arxiv.org/abs/1910.14294v1), §§2–3 (not read; unverified).
