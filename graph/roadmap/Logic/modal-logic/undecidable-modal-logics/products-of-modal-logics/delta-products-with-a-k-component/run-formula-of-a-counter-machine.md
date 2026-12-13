# The run formula of a counter machine

Let $M$ be a [counter machine](counter-machines-with-terminal-states.md) with states $Q$, initial state $q_{\mathsf{ini}}$, terminal states $H$, counters $c_0, \dots, c_{N-1}$ and instruction sets $I_q$. Take the variables $\mathsf C^\circ_i$, $\mathsf C^\bullet_i$ ($i < N$) and the formulas of the page on [lossy and insertion-error counter formulas](lossy-and-insertion-error-counter-formulas.md), with the abbreviations of the page on the [grid formula](delta-product-grid-formula.md), and take distinct propositional variables $\mathsf S_q$, for $q \in Q$, different from every $\mathsf C^\circ_i$ and $\mathsf C^\bullet_i$. For each operation $\alpha \in \mathit{Op}_C$, define

$$
\mathsf{do}^\circ(\alpha) :=
\begin{cases}
\mathsf{inc}^\circ_i \wedge \bigwedge_{i \neq j < N} \mathsf{fix}^\circ_j, & \text{if } \alpha = c_i^{++},\\
\mathsf{dec}^\circ_i \wedge \bigwedge_{i \neq j < N} \mathsf{fix}^\circ_j, & \text{if } \alpha = c_i^{--},\\
\Box^+_v\Box_h\neg\mathsf C^\circ_i \wedge \bigwedge_{i \neq j < N} \mathsf{fix}^\circ_j, & \text{if } \alpha = c_i^{??},
\end{cases}
$$

$$
\mathsf{do}^\bullet(\alpha) :=
\begin{cases}
\mathsf{inc}^\bullet_i \wedge \bigwedge_{i \neq j < N} \mathsf{fix}^\bullet_j, & \text{if } \alpha = c_i^{++},\\
\mathsf{dec}^\bullet_i \wedge \bigwedge_{i \neq j < N} \mathsf{fix}^\bullet_j, & \text{if } \alpha = c_i^{--},\\
\Box^+_v\neg\mathsf C^\bullet_i \wedge \bigwedge_{i \neq j < N} \mathsf{fix}^\bullet_j, & \text{if } \alpha = c_i^{??},
\end{cases}
$$

where $\bigwedge_{i \neq j < N}$ ranges over the $j < N$ with $j \neq i$, and, for each state $q \in Q$,

$$
\widehat{\mathsf S}_q := \mathsf S_q \wedge \bigwedge_{q \neq q' \in Q} \neg\mathsf S_{q'}.
$$

The *run formula* $\varphi_M$ is the conjunction of the three formulas

$$
\begin{aligned}
&\Box_h\Bigl(\delta \to \Bigl(\widehat{\mathsf S}_{q_{\mathsf{ini}}} \wedge \Box^+_v \bigwedge_{i < N}(\neg\mathsf C^\circ_i \wedge \neg\mathsf C^\bullet_i)\Bigr)\Bigr),\\
&\Box_h\bigwedge_{q \in Q - H}\Bigl(\widehat{\mathsf S}_q \to \bigvee_{\langle\alpha, q'\rangle \in I_q}\bigl(\Box_h\widehat{\mathsf S}_{q'} \wedge \mathsf{do}^\circ(\alpha) \wedge \mathsf{do}^\bullet(\alpha)\bigr)\Bigr),\\
&\Box_h\bigvee_{q \in Q - H}\widehat{\mathsf S}_q.
\end{aligned}
$$

The page assumes that an empty conjunction is $\neg\bot$ and an empty disjunction is $\bot$, and that the index $i$ in the first formula ranges over all $i < N$.

## Remarks

The source prints the first formula as "$\Box_h\bigl(\delta \to (\widehat{\mathsf S}_{q_{\mathsf{ini}}} \wedge \Box^+_v(\neg\mathsf C^\circ_i \wedge \neg\mathsf C^\bullet_i))\bigr)$, (10)" (p. 470), with $i$ not bound, and uses it in the proof of Lemma 2.3 as "As $\vec c^{\,\circ}(0) = \vec c^{\,\bullet}(0) = \vec 0$ by (10), the lemma will follow." (p. 471), which concerns every counter. It introduces "a fresh propositional variable $\mathsf S_q$" for "each state $q \in Q$" (p. 470). The page adds the reading of $i$ in (10) and the conventions for empty conjunctions and disjunctions.

## Depends on

- [Counter machines with terminal states](counter-machines-with-terminal-states.md)
- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a K component](delta-product-grid-formula.md)
- [Lossy and insertion-error counter formulas](lossy-and-insertion-error-counter-formulas.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 5, p. 470, the formulas $\mathsf{do}^\circ(\alpha)$, $\mathsf{do}^\bullet(\alpha)$, $\widehat{\mathsf S}_q$ (formula (9)) and $\varphi_M$, the conjunction of formulas (10), (11) and (12); p. 471, the use of (10) in the proof of Lemma 2.3.
