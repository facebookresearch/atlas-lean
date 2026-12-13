# The three-counter tree automaton of a two-counter machine

Given a [two-counter machine](two-counter-machine-acceptance.md) $M=(Q,q_0,F,T)$, define the [reset-free tree automaton](pathwise-parikh-tree-automata.md) $\mathcal A_M$ as follows. Its alphabet has a binary symbol $\sigma$, a unary symbol $\gamma$ and a leaf $\alpha$. Its states are $Q$ and four fresh checking states $P_1,P_2,E_1,E_2$. Its initial state is $q_0$ and its leaf constraint is the diagonal $C=\{(j,j,j):j\in\mathbb N\}$. A vector $(s_1,s_2,\ell)$ on the simulation path represents counter values $s_1-\ell$ and $s_2-\ell$.

Set $u_1=(2,1,1)$, $u_2=(1,2,1)$, $v_1=(0,1,1)$ and $v_2=(1,0,1)$. For each transition from $q$ to $q'$ acting on counter $i$, include the corresponding rule:

- Increment: $q\to\gamma(q'(u_i))$.
- Decrement: $q\to\sigma(P_i(v_i),q'(v_i))$. **Both** children receive the decrement update.
- Zero test: $q\to\sigma(E_i(\mathbf 0),q'(\mathbf 0))$. Both children inherit the unmodified vector.

For each $f\in F$, include $f\to\alpha$. For each checking state $H$, include $H\to\alpha$ and the unary loops $H\to\gamma(H(d))$ for precisely the increments $d$ in its row:

| State | Allowed loop increments |
| --- | --- |
| $P_1$ | $(0,1,0)$, $(0,0,1)$, $(1,0,1)$ |
| $P_2$ | $(1,0,0)$, $(0,0,1)$, $(0,1,1)$ |
| $E_1$ | $(1,0,1)$, $(0,1,0)$ |
| $E_2$ | $(0,1,1)$, $(1,0,0)$ |

There are no other rules. In particular, a right child continues the machine simulation, whereas a left child of a binary rule can generate only a unary chain ending in $\alpha$.

## Depends on

- [Two-counter machines with designated final states](two-counter-machine-acceptance.md)
- [Non-global Parikh tree automata and their languages](pathwise-parikh-tree-automata.md)

## Proof depends on

None.

## Sources

- L. Herrmann and J. Osterholzer, [“Non-Global Parikh Tree Automata”](https://doi.org/10.4204/EPTCS.407.8), *EPTCS* 407 (NCMA 2024), §6, pp. 113–114, construction in the proof of Theorem 2. The states $P_i$ and $E_i$ are the paper's $<_{i}$ and $=_{i}$, respectively.
