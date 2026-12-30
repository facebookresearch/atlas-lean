# Testing a pair of proposed strategy traces

Let $i$ be one input, $O$ a finite set of outputs disjoint from it and $f:(2^{\{i\}})^*\to 2^O$ a strategy. Let $T_f$ be its traces, with output at time $t$ determined by the first $t$ inputs. Use fresh propositional variables $q_x,p_x$ for each $x\in\{i\}\cup O$. A tuple of their streams describes a proposed trace. Write

$$
E_S(u,v)=\bigwedge_{x\in S}G(u_x\leftrightarrow v_x),
\qquad \pi_x=x_\pi,
$$

where $G=\neg F\neg$. Let $R(q,p)$ be any Boolean, next and eventually formula on the proposed traces, evaluated at time zero. Then

$$
\forall u\in T_f\ \exists v\in T_f:\ R(u,v)
$$

holds if and only if the following HyperQPTL sentence holds on the strategy traces:

$$
\forall q.\ \exists p.\ \forall\pi.\quad
\bigl(E_{\{i\}}(p,\pi)\to E_O(p,\pi)\bigr)
\land\bigl((E_{\{i\}}(p,q)\land\neg E_O(p,q))\lor R(q,p)\bigr).
$$

Each tuple quantifier binds the input copy first and then the output copies, one proposition at a time. The only occurrences indexed by $\pi$ concern the original input and outputs. The initial values of the fresh propositions on traces are immaterial.

## Depends on

- [HyperQPTL](hyperqptl.md)
- [Realizability of HyperQPTL formulas](realizability-of-hyperqptl-formulas.md)

## Proof depends on

None.

## Sources

Derived here. For the reduction problem, see B. Finkbeiner, C. Hahn, J. Hofmann and L. Tentrup, *Realizing ω-regular hyperproperties*, arXiv:2101.07161v1, §4.2, Theorem 4, pp. 16–18.
