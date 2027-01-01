# Compatible and fair executions of a System strategy

Fix a population and alphabet with [event sets](process-executions.md) $E_{\mathrm{s}}$ for
System and $E_{\mathrm{e}}$ for Environment. A System strategy $\sigma$ assigns to every
finite execution either an event in $E_{\mathrm{s}}$ or the instruction $\varepsilon$ to
wait.

Write $w_{<i}$ for the prefix of an execution $w$ strictly before position $i$. The execution
is *compatible* with $\sigma$ if whenever $w_i$ is a System event, $w_i=\sigma(w_{<i})$.

Fairness with respect to $\sigma$ is a separate condition:

- A finite $w$ is fair exactly when $\sigma(w)=\varepsilon$.
- An infinite $w$ is fair exactly when, if $\sigma(w_{<i})$ is a System event for infinitely
  many $i$, then $w_i$ is a System event for infinitely many $i$.

## Depends on

- [Processes, events and executions](process-executions.md)

## Proof depends on

None.

## Sources

- ATLAS, *Parameterized synthesis for first-order logic over data words is undecidable*
  (`915ba62653a1`, Synthesis), citing B. Bérard, B. Bollig, M. Lehaut and N. Sznajder,
  *Parameterized synthesis for fragments of first-order logic over data words*, FoSSaCS 2020,
  pp. 97–118, [arXiv:1910.14294v1](https://arxiv.org/abs/1910.14294v1), §§2–3 (not read; unverified).
