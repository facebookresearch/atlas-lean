# Satisfaction in an epistemic model

Satisfaction of an epistemic formula at a world $w$
of a model $M$ is defined by recursion on the formula, writing $R_i$ for the accessibility
relation of agent $i$ in $M$: an atom $a$ holds at $w$ when the valuation of $M$ makes $a$ true at
$w$; $\bot$ holds at no world; $\varphi \to \psi$ holds at $w$ when $\psi$ holds at $w$ whenever
$\varphi$ does; $K_i \varphi$ holds at $w$ when $\varphi$ holds at every world $v$ with
$w \mathrel{R_i} v$; $C_G \varphi$ holds at $w$ when $\varphi$ holds at every world reachable from
$w$ by a finite chain of steps $u \mathrel{R_i} u'$ with $i \in G$, zero steps included; and
$[!\varphi]\psi$ holds at $w$ when, if $\varphi$ holds at $w$, then $\psi$ holds at $w$ in the
submodel of $M$ consisting of the worlds where $\varphi$ holds.
