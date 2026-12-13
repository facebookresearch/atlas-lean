# The run formula of a counter machine for a linear component

Let $M$ be a [counter machine](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md) with states $Q$, initial state $q_{\mathsf{ini}}$, terminal states $H$, counters $c_0, \dots, c_{N-1}$ and instruction sets $I_q$. Take the formula $\xi_M$ and the variables $\mathsf{In}^\circ_i$, $\mathsf{Out}^\circ_i$, $\mathsf{In}^\bullet_i$, $\mathsf{Out}^\bullet_i$ ($i < N$) of the page on the [persistence formula](persistence-formula-of-a-counter-machine.md), the formulas of the page on [lossy and insertion-error counter formulas for a linear component](linear-counter-formulas.md), and the abbreviations of the page on the [grid formula](linear-grid-formula.md), and take distinct propositional variables $\mathsf S_q$, for $q \in Q$, different from every $\mathsf{In}^\circ_i$, $\mathsf{Out}^\circ_i$, $\mathsf{In}^\bullet_i$ and $\mathsf{Out}^\bullet_i$. For each operation $\alpha \in \mathit{Op}_C$, define

$$
\mathsf{lin\_do}^\circ(\alpha) :=
\begin{cases}
\mathsf{lin\_inc}^\circ_i \wedge \bigwedge_{i \neq j < N} \mathsf{lin\_fix}^\circ_j, & \text{if } \alpha = c_i^{++},\\
\mathsf{lin\_dec}^\circ_i \wedge \bigwedge_{i \neq j < N} \mathsf{lin\_fix}^\circ_j, & \text{if } \alpha = c_i^{--},\\
\Box^+_v(\Box_h\mathsf{In}^\circ_i \to \Box_h\mathsf{Out}^\circ_i) \wedge \bigwedge_{i \neq j < N} \mathsf{lin\_fix}^\circ_j, & \text{if } \alpha = c_i^{??},
\end{cases}
$$

$$
\mathsf{lin\_do}^\bullet(\alpha) :=
\begin{cases}
\mathsf{lin\_inc}^\bullet_i \wedge \bigwedge_{i \neq j < N} \mathsf{lin\_fix}^\bullet_j, & \text{if } \alpha = c_i^{++},\\
\mathsf{lin\_dec}^\bullet_i \wedge \bigwedge_{i \neq j < N} \mathsf{lin\_fix}^\bullet_j, & \text{if } \alpha = c_i^{--},\\
\Box^+_v(\mathsf{In}^\bullet_i \to \mathsf{Out}^\bullet_i) \wedge \bigwedge_{i \neq j < N} \mathsf{lin\_fix}^\bullet_j, & \text{if } \alpha = c_i^{??},
\end{cases}
$$

where $\bigwedge_{i \neq j < N}$ ranges over the $j < N$ with $j \neq i$, and, for each state $q \in Q$,

$$
\widehat{\mathsf S}_q := \mathsf S_q \wedge \bigwedge_{q \neq q' \in Q} \neg\mathsf S_{q'}.
$$

The *run formula* $\psi_M$ is the conjunction of $\xi_M$ and the three formulas

$$
\begin{aligned}
&\widehat{\mathsf S}_{q_{\mathsf{ini}}} \wedge \Box^+_v \bigwedge_{i < N}\bigl(\neg\mathsf{In}^\circ_i \wedge \neg\mathsf{Out}^\circ_i \wedge \neg\mathsf{In}^\bullet_i \wedge \neg\mathsf{Out}^\bullet_i\bigr),\\
&\Box^+_h\bigwedge_{q \in Q - H}\Bigl[\Diamond^+_v\widehat{\mathsf S}_q \to \bigvee_{\langle\alpha, q'\rangle \in I_q}\Bigl(\mathsf{lin\_do}^\circ(\alpha) \wedge \mathsf{lin\_do}^\bullet(\alpha) \wedge \Box^+_v\bigl(\Diamond_h\delta \wedge \Box_h\Box_h\neg\delta \to \Box_h(\delta \to \widehat{\mathsf S}_{q'})\bigr)\Bigr)\Bigr],\\
&\Box^+_h\Box^+_v\Bigl(\delta \to \bigvee_{q \in Q - H}\widehat{\mathsf S}_q\Bigr).
\end{aligned}
$$

The page assumes that an empty conjunction is $\neg\bot$ and an empty disjunction is $\bot$, and that the index $i$ in the first formula ranges over all $i < N$.

## Remarks

The source prints the first formula as "$\widehat{\mathsf S}_{q_{\mathsf{ini}}} \wedge \Box^+_v(\neg\mathsf{In}^\circ_i \wedge \neg\mathsf{Out}^\circ_i \wedge \neg\mathsf{In}^\bullet_i \wedge \neg\mathsf{Out}^\bullet_i)$, (24)" (p. 478), with $i$ not bound, and uses it in the proof of Lemma 4.3 as "As $\vec c^{\,\circ}(0) = \vec c^{\,\bullet}(0) = \vec 0$ by (24), the lemma will follow." (p. 478), which concerns every counter. It introduces "a fresh propositional variable $\mathsf S_q$" for "each state $q \in Q$" and defines "the formula $\widehat{\mathsf S}_q$ as in (9)" (p. 477), formula (9) being on p. 470. The page adds the reading of $i$ in (24) and the conventions for empty conjunctions and disjunctions.

## Depends on

- [Counter machines with terminal states](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md)
- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a linear component](linear-grid-formula.md)
- [The persistence formula of a counter machine](persistence-formula-of-a-counter-machine.md)
- [Lossy and insertion-error counter formulas for a linear component](linear-counter-formulas.md)

## Proof depends on

None.

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 5, p. 470, formula (9); Section 6, p. 477, the formulas $\mathsf{lin\_do}^\circ(\alpha)$ and $\mathsf{lin\_do}^\bullet(\alpha)$ and the variables $\mathsf S_q$; p. 478, formulas (24), (25) and (26), the formula $\psi_M$, and the use of (24) in the proof of Lemma 4.3.
