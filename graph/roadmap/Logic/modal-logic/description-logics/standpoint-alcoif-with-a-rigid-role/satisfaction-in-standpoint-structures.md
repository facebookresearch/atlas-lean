# Satisfaction of first-order standpoint formulae

Let $\mathfrak M = \langle \Delta, \Pi, \sigma, \gamma\rangle$ be a [standpoint structure](standpoint-structures.md) for a signature $\langle \mathbf P, \mathbf C, \mathbf S\rangle$, and let $\mathbf V$ be the set of variables of [first-order standpoint logic](first-order-standpoint-logic.md). A *variable assignment* is a map $v : \mathbf V \to \Delta$; for $x \in \mathbf V$ and $\delta \in \Delta$, the assignment $v_{\{x \mapsto \delta\}}$ maps $x$ to $\delta$ and every other variable $y$ to $v(y)$. At a precisification $\pi \in \Pi$ and under an assignment $v$, a term $t$ denotes the element $t^{\gamma(\pi), v} = v(x)$ if $t = x \in \mathbf V$, and $t^{\gamma(\pi), v} = a^{\gamma(\pi)}$ if $t = a \in \mathbf C$. The map $\sigma$ extends from the standpoint symbols to all standpoint expressions by $\sigma(e_1 \cap e_2) = \sigma(e_1) \cap \sigma(e_2)$, $\sigma(e_1 \cup e_2) = \sigma(e_1) \cup \sigma(e_2)$ and $\sigma(e_1 \setminus e_2) = \sigma(e_1) \setminus \sigma(e_2)$.

For $\pi \in \Pi$ and an assignment $v$, the satisfaction relation $\mathfrak M, \pi, v \models \varphi$ is defined by induction on the formula $\varphi$:

- $\mathfrak M, \pi, v \models P(t_1, \dots, t_k)$ if and only if $(t_1^{\gamma(\pi), v}, \dots, t_k^{\gamma(\pi), v}) \in P^{\gamma(\pi)}$;
- $\mathfrak M, \pi, v \models t_1 \doteq t_2$ if and only if $t_1^{\gamma(\pi), v} = t_2^{\gamma(\pi), v}$;
- $\mathfrak M, \pi, v \models \neg\varphi$ if and only if $\mathfrak M, \pi, v \not\models \varphi$;
- $\mathfrak M, \pi, v \models \varphi \wedge \psi$ if and only if $\mathfrak M, \pi, v \models \varphi$ and $\mathfrak M, \pi, v \models \psi$;
- $\mathfrak M, \pi, v \models \exists^{\lhd n} x.\varphi$ if and only if the set of elements $\delta \in \Delta$ with $\mathfrak M, \pi, v_{\{x \mapsto \delta\}} \models \varphi$ has cardinality $\lhd\, n$;
- $\mathfrak M, \pi, v \models \lozenge_e \varphi$ if and only if $\mathfrak M, \pi', v \models \varphi$ for some $\pi' \in \sigma(e)$.

Further, $\mathfrak M, \pi \models \varphi$ if $\mathfrak M, \pi, v \models \varphi$ for every assignment $v : \mathbf V \to \Delta$, and $\mathfrak M \models \varphi$ if $\mathfrak M, \pi \models \varphi$ for every $\pi \in \Pi$; then $\mathfrak M$ is a *model* of $\varphi$.

## Depends on

- [Standpoint structures](standpoint-structures.md)
- [Formulae of first-order standpoint logic](first-order-standpoint-logic.md)

## Sources

- L. Gómez Álvarez and S. Rudolph, "Putting Perspective into OWL [sic]: Complexity-Neutral Standpoint Reasoning for Ontology Languages via Monodic S5 over Counting Two-Variable First-Order Logic", in M. Ortiz, R. Wassermann and T. Schaub (eds.), *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, IJCAI Organization, 2025, pp. 366–375, doi:10.24963/kr.2025/36; read in the [proceedings PDF](https://proceedings.kr.org/2025/36/kr2025-0036-gomez-alvarez-et-al.pdf), whose page numbers are used: Section 2.1, Definition 3, p. 367.
