# A model of the grid and run formulas yields lossy and insertion-error runs along one instruction sequence

Let $M$ be a [counter machine](counter-machines-with-terminal-states.md) with initial state $q_{\mathsf{ini}}$ and counters $c_0, \dots, c_{N-1}$, and let $\varphi_M$ be its [run formula](run-formula-of-a-counter-machine.md). Let $\mathfrak F_h = \langle W_h, R_h\rangle$ and $\mathfrak F_v = \langle W_v, R_v\rangle$ be unimodal frames and $\mathfrak M$ a model based on their [δ-product](../delta-products-of-modal-logics.md) $\mathfrak F_h \times^\delta \mathfrak F_v$ such that $\mathfrak M, \langle r_h, r_v\rangle \models \mathsf{grid} \wedge \varphi_M$, where $\mathsf{grid}$ is the [grid formula](delta-product-grid-formula.md). Let $x_n$, for $n < \omega$, be points satisfying conditions (i)–(iv) of [grid generation](grid-generation-in-delta-products.md), and let $\Sigma^\circ_i(n)$ and $\Sigma^\bullet_i(n)$ be the sets of points defined from them on the page on [lossy and insertion-error counting](lossy-and-insertion-error-counting.md). Let $q_0 := q_{\mathsf{ini}}$, and for all $i < N$ and $n < \omega$ let $c^\circ_i(n) := |\Sigma^\circ_i(n)|$ and

$$
c^\bullet_i(n) :=
\begin{cases}
c^\bullet_i(n-1) + 1, & \text{if } \Sigma^\bullet_i(n) \text{ is infinite},\\
|\Sigma^\bullet_i(n)|, & \text{otherwise}.
\end{cases}
$$

Then there is an infinite sequence $\vec\tau = \langle\langle\alpha_n, q_n\rangle : 0 < n < \omega\rangle$ of instructions of $M$ such that $\langle\langle q_n, \vec c^{\,\circ}(n)\rangle : n < \omega\rangle$ is a [lossy $\vec\tau$-run](lossy-runs-of-counter-machines.md) of $M$ and $\langle\langle q_n, \vec c^{\,\bullet}(n)\rangle : n < \omega\rangle$ is an [insertion-error $\vec\tau$-run](insertion-error-runs-of-counter-machines.md) of $M$, where $\vec c^{\,\circ}(n) = \langle c^\circ_0(n), \dots, c^\circ_{N-1}(n)\rangle$ and $\vec c^{\,\bullet}(n) = \langle c^\bullet_0(n), \dots, c^\bullet_{N-1}(n)\rangle$.

## Remarks

The source states: "**Lemma 2.3.** (lossy and insertion-error run-emulation) Suppose that $\mathfrak M, \langle r_h, r_v\rangle \models \mathsf{grid} \wedge \varphi_M$. Let $q_0 := q_{\mathsf{ini}}$, and for all $i < N$, $n < \omega$, let $c^\circ_i(n) := |\Sigma^\circ_i(n)|$ and [$c^\bullet_i(n)$ as displayed above]. Then there exists an infinite sequence $\vec\tau = \langle\langle\alpha_n, q_n\rangle : 0 < n < \omega\rangle$ of instructions such that $\langle\langle q_n, \vec c^{\,\circ}(n)\rangle : n < \omega\rangle$ is a lossy $\vec\tau$-run of $M$, and $\langle\langle q_n, \vec c^{\,\bullet}(n)\rangle : n < \omega\rangle$ is an insertion-error $\vec\tau$-run of $M$." (pp. 470–471). Its proof includes "Using Claim 2.2(i)–(iii), it is easy to check that $\langle q_{n-1}, \vec c^{\,\circ}(n-1)\rangle \xrightarrow[\mathit{lossy}]{\alpha_n} \langle q_n, \vec c^{\,\circ}(n)\rangle$." (p. 471).

The source states the lemma in the proof of Theorem 2, for a model based on "the δ-product of some frame $\mathfrak F_h = \langle W_h, R_h\rangle$ in $\mathrm{Fr}\,L_h$ and some frame $\mathfrak F_v = \langle W_v, R_v\rangle$ in $\mathrm{Fr}\,L_v$" (p. 468); the page states it for any two unimodal frames.

## Depends on

- [Counter machines with terminal states](counter-machines-with-terminal-states.md)
- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a K component](delta-product-grid-formula.md)
- [Grid generation in δ-products](grid-generation-in-delta-products.md)
- [Lossy and insertion-error counting in δ-product models](lossy-and-insertion-error-counting.md)
- [The run formula of a counter machine](run-formula-of-a-counter-machine.md)
- [Lossy runs of a counter machine along an instruction sequence](lossy-runs-of-counter-machines.md)
- [Insertion-error runs of a counter machine along an instruction sequence](insertion-error-runs-of-counter-machines.md)

## Proof depends on

- [Lossy and insertion-error counting in δ-product models](lossy-and-insertion-error-counting.md)

## Sources

- C. Hampson, S. Kikot and A. Kurucz, "The decision problem of modal product logics with a diagonal, and faulty counter machines", *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 5, pp. 470–471, Lemma 2.3 and its proof.
