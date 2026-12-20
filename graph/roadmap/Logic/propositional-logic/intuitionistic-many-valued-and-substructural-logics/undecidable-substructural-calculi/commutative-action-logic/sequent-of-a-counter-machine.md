# The sequent of a 3-counter machine on an input

For a deterministic 3-counter machine, a formula $E$ encodes its instructions, a formula $D$ the admissible final configurations, and the sequent $E^*, q_S, \mathsf{a}^x \vdash D$ its run on input $x$.

Let $\mathcal{M}$ be a [deterministic 3-counter machine](deterministic-three-counter-machines.md) with state set $Q$. Take as variables of [$\mathbf{CommACT}_\omega$](infinitary-commutative-action-logic-calculus.md) the states in $Q$ and six further distinct variables $\mathsf{a}$, $\mathsf{b}$, $\mathsf{c}$, $z_{\mathsf{a}}$, $z_{\mathsf{b}}$ and $z_{\mathsf{c}}$. The configuration $\langle q, a, b, c \rangle$ is encoded by the multiset $q, \mathsf{a}^a, \mathsf{b}^b, \mathsf{c}^c$ (with $a$ copies of $\mathsf{a}$, $b$ copies of $\mathsf{b}$ and $c$ copies of $\mathsf{c}$). Each instruction $I$ of $\mathcal{M}$ is encoded by the formula $A_I$:

$$
A_{\mathrm{inc}(p, r, q)} = p \multimap (q \cdot r), \qquad
A_{\mathrm{jzdec}(p, r, q_0, q_1)} = \big((p \cdot r) \multimap q_1\big) \wedge \big(p \multimap (q_0 \vee z_r)\big).
$$

With $N_r = z_r \multimap z_r$ for $r \in \{\mathsf{a}, \mathsf{b}, \mathsf{c}\}$, let

$$
E = N_{\mathsf{a}} \wedge N_{\mathsf{b}} \wedge N_{\mathsf{c}} \wedge \bigwedge_I A_I, \qquad
D = \Big(\mathsf{a}^* \cdot \mathsf{b}^* \cdot \mathsf{c}^* \cdot \bigvee_{q \in Q} q\Big) \vee (\mathsf{b}^* \cdot \mathsf{c}^* \cdot z_{\mathsf{a}}) \vee (\mathsf{a}^* \cdot \mathsf{c}^* \cdot z_{\mathsf{b}}) \vee (\mathsf{a}^* \cdot \mathsf{b}^* \cdot z_{\mathsf{c}}),
$$

where $I$ ranges over the instructions of $\mathcal{M}$. The *sequent of $\mathcal{M}$ on input $x$* is

$$
E^*, q_S, \mathsf{a}^x \vdash D. \qquad (*)
$$

For $k \in \mathbb{N}$ and a configuration $\langle p, a, b, c \rangle$, the sequent $E^k, p, \mathsf{a}^a, \mathsf{b}^b, \mathsf{c}^c \vdash D$ has $k$ copies of $E$ in its antecedent.

The page assumes that products, conjunctions and disjunctions of more than two formulas are bracketed to the left, with the instructions in $\bigwedge_I$ and the states in $\bigvee_{q \in Q}$ taken in a fixed order.

## Depends on

- [Deterministic 3-counter machines](deterministic-three-counter-machines.md)
- [The infinitary calculus CommACTω](infinitary-commutative-action-logic-calculus.md)

## Proof depends on

None.

## Remarks

The source writes these products, conjunctions and disjunctions without brackets (Section 3.2, p. 10); the page adds the bracketing above. The source announces two extra variables, $z_{\mathsf{a}}$ and $z_{\mathsf{b}}$, for the formula of $\mathrm{jzdec}(p, r, q_0, q_1)$ (p. 10), and then also uses $z_{\mathsf{c}}$, in $N_{\mathsf{c}} = z_{\mathsf{c}} \multimap z_{\mathsf{c}}$ and in $D$; the page takes three variables.

The source's claims beyond the statement above. The source adapts, with small changes, the encoding of instructions and configurations of Lincoln et al. [15] (p. 3), that is, P. Lincoln, J. Mitchell, A. Scedrov and N. Shankar, *Decision problems for propositional linear logic*, Annals of Pure and Applied Logic 56(1–3):239–311, 1992.

## Sources

- S. L. Kuznetsov, "Commutative action logic", *Journal of Logic and Computation* 33(6):1437–1462, 2023, doi:[10.1093/logcom/exac008](https://doi.org/10.1093/logcom/exac008); read as arXiv:2102.11639v1, <https://arxiv.org/abs/2102.11639v1>: Section 3.2, pp. 9–10, and Theorem 6 and Lemma 1, p. 11.
