# Steady water flow with prescribed pump settings and reservoir data

Let a finite network have nodes $V$ and arcs $E$. Each arc $e$ has distinct endpoints, a tail $u_e$ and a head $v_e$. Its signed flow $q_e$ is positive towards $v_e$. Use real nodal heads $H_i$ and net inflows $d_i$, positive for withdrawal from the network and negative for supply. A steady state $(q,H,d)$ satisfies

$$
d_i=\sum_{e:v_e=i}q_e-\sum_{e:u_e=i}q_e,\qquad
H_{u_e}-H_{v_e}=D_e(q_e)
$$

at every node $i$ and on every arc $e$. Each $D_e$ is a fixed passive signed power law, a lossy bypass law or the negative of the gain of a running pump at a prescribed speed. Every flow must lie in the domain of its law. All device settings are fixed.

In the single-reference problem all $d_i$ and the head at one reference node are given. A valve at a reference reservoir sets the head, while valves at the other reservoirs and tanks set flows. In the mixed problem one specifies heads on a nonempty set $R\subseteq V$ of nodes and net inflows on $V\setminus R$. The net inflows on $R$ are then unknowns, subject to the same balance equations. The equations do not determine settings of additional control valves.

## Depends on

- [Pipe-flow equations on a network](../passive-pipe-networks-on-an-arc-incidence-matrix/is-pipe-flow-equations.md), for the incidence and net inflow convention only
- [Signed head drop for a pipe, running pump or lossy bypass](pipe-and-pump-head-drop.md)

## Sources

- M. K. Singh and V. Kekatos, [*On the Flow Problem in Water Distribution Networks: Uniqueness and Solvers*](https://doi.org/10.1109/TCNS.2020.3029150), *IEEE Transactions on Control of Network Systems* **8** (2021), no. 1, 462–474. Locations in [arXiv:1901.03676v2](https://arxiv.org/pdf/1901.03676v2): §II, (1)–(5), pp. 2–3, and §III, Definition 1 and Proposition 1, pp. 3–4. The variable $d$ here is the negative of the paper’s injection vector.
