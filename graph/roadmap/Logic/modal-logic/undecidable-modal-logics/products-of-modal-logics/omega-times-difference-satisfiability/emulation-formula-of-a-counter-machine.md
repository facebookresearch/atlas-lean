# The formula φ of a counter machine

Let $\mathcal M = (Q, q_{\mathsf{init}}, n, \Delta, H)$ be a [counter machine](counter-machines-given-by-labelled-transitions.md). Take a propositional variable $S_q$ for each $q \in Q$, such that these variables are distinct from one another, from the variables $c$ and $d$ of the [forward grid formula](forward-grid-formula.md) and from the variables of the [counter formulas](counter-formulas.md) for the $n$ counters of $\mathcal M$, and write

$$
\widehat S_q := S_q \wedge \bigwedge_{q' \in Q,\, q' \neq q} \neg S_{q'} \qquad (q \in Q).
$$

With the formulas $\mathsf{Do}_\alpha$ of the [counter operation formulas](counter-operation-formulas.md), $\varphi_{\mathcal M}$ is the conjunction of the three formulas

$$
\widehat S_{q_{\mathsf{init}}} \wedge \bigwedge_{i < n}\Box_1^+\neg p_i,
$$

$$
\Box_0^+\bigwedge_{q \in Q - H}\Bigl(\Diamond_1^+(c \wedge \widehat S_q) \to \bigvee_{(q, \alpha, q') \in \Delta}\bigl(\mathsf{Do}_\alpha \wedge \Box_1^+(d \to \Box_0(c \to \widehat S_{q'}))\bigr)\Bigr),
$$

$$
\Box_0^+\Box_1^+\bigwedge_{h \in H}\neg\widehat S_h.
$$

The first describes the initial configuration, the second the transitions of $\mathcal M$, and the third excludes the halting states. For $q \in Q - H$ the disjunction is not empty, since $q$ is the first state of some transition; the page reads an empty conjunction as $\top$.

## Remarks

The thesis writes the three formulas with $\Box^+_h$, $\Box^+_v$, $\Diamond^+_v$ and $\Box_h$ for $\Box^+_0$, $\Box^+_1$, $\Diamond^+_1$ and $\Box_0$, and $\mathsf{Do}^{fw}_\alpha$ for $\mathsf{Do}_\alpha$, as (8.17), (8.18) and (8.19) (Section 8.3.1, p. 120). The page adds that the variables are distinct and the reading of the empty conjunction.

## Depends on

- [Counter machines given by labelled transitions](counter-machines-given-by-labelled-transitions.md)
- [The forward grid formula](forward-grid-formula.md)
- [The counter formulas](counter-formulas.md)
- [The counter operation formulas](counter-operation-formulas.md)

## Proof depends on

None.

## Sources

- C. Hampson, *Two-dimensional modal logics with difference relations*, PhD thesis, King's College London, February 2016; read in the King's Research Portal copy, <https://kclpure.kcl.ac.uk/ws/portalfiles/portal/51618237/2016_Hampson_Christopher_1154206_ethesis.pdf>, whose printed page numbers are used: Section 8.3.1, p. 120, the variables $S_q$, the formulas $\widehat S_q$ and the formula $\varphi_{\mathcal M}$, the conjunction of (8.17), (8.18) and (8.19).
