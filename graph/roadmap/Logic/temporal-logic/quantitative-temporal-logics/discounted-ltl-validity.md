# Threshold validity in discounted LTL

Fix a set $AP$ of atomic propositions and a set $\mathcal{D}$ of
[discounting functions](discounting-functions.md). Given a
[discounted LTL formula with averaging](discounted-ltl-formulas.md) $\varphi$
over $AP$ and $\mathcal{D}$ and a rational threshold $v \in [0,1]$, the
validity problem asks whether $\varphi$ is *valid above* $v$: for every
infinite computation $\pi \in (2^{AP})^\omega$, the initial
[satisfaction value](discounted-ltl-values.md) $[\![\pi,\varphi]\!] = V_0^\pi(\varphi)$
is strictly greater than $v$.
