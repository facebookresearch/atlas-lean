# IDerivable

Intuitionistic natural deduction with equality: derivability of the formula $\varphi$ in $n$
free variables from the hypotheses $\Gamma$ and the closed axioms $T$. It is the least relation
closed under the assumption rule, the use of an axiom of $T$, ex falso, introduction and
elimination of $\to$, $\wedge$ and $\vee$, $\forall$-introduction from a derivation in the
context weakened by a fresh last variable, $\forall$-elimination and $\exists$-introduction at
any term, $\exists$-elimination (from $\exists\varphi$, and the weakened $\psi$ derived from
$\varphi$ and the context weakened by a fresh last variable, infer $\psi$), $t = t$, and
$s=t\wedge\varphi[s]\to\varphi[t]$; it has no other rule, in particular no reductio ad absurdum.
