# A model of the linear grid and run formulas yields lossy and insertion-error runs along one instruction sequence

Let $M$ be a [counter machine](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md) with initial state $q_{\mathsf{ini}}$ and counters $c_0, \dots, c_{N-1}$, and let $\psi_M$ be its [run formula for a linear component](linear-run-formula-of-a-counter-machine.md). Let $\mathfrak F_h = \langle W_h, R_h\rangle$ and $\mathfrak F_v = \langle W_v, R_v\rangle$ be unimodal frames such that $R_h$ is transitive and weakly connected, and let $\mathfrak M$ be a model based on their [δ-product](../delta-products-of-modal-logics.md) $\mathfrak F_h \times^\delta \mathfrak F_v$ such that $\mathfrak M, \langle r_h, r_v\rangle \models \mathsf{lingrid} \wedge \psi_M$, where $\mathsf{lingrid}$ is the [grid formula](linear-grid-formula.md). Let $x_n$, for $n < \omega$, be points satisfying conditions (i)–(iv) of [grid generation](grid-generation-with-a-linear-component.md), and let $\Delta^\circ_i(n)$ and $\Delta^\bullet_i(n)$ be the sets of points defined from them on the page on [lossy and insertion-error counting](linear-lossy-and-insertion-error-counting.md). Put $q_0 := q_{\mathsf{ini}}$ and, for every $i < N$ and every $n < \omega$, $c^\circ_i(n) := |\Delta^\circ_i(n)|$ and

$$
c^\bullet_i(n) :=
\begin{cases}
c^\bullet_i(n-1) + 1, & \text{if } \Delta^\bullet_i(n) \text{ is infinite},\\
|\Delta^\bullet_i(n)|, & \text{otherwise}.
\end{cases}
$$

Then $M$ has an infinite sequence $\vec\tau = \langle\langle\alpha_n, q_n\rangle : 0 < n < \omega\rangle$ of instructions for which the sequence $\langle\langle q_n, \vec c^{\,\circ}(n)\rangle : n < \omega\rangle$ is a [lossy $\vec\tau$-run](../delta-products-with-a-k-component/lossy-runs-of-counter-machines.md) of $M$, and the sequence $\langle\langle q_n, \vec c^{\,\bullet}(n)\rangle : n < \omega\rangle$ an [insertion-error $\vec\tau$-run](../delta-products-with-a-k-component/insertion-error-runs-of-counter-machines.md) of $M$, where $\vec c^{\,\circ}(n) = \langle c^\circ_0(n), \dots, c^\circ_{N-1}(n)\rangle$ and $\vec c^{\,\bullet}(n) = \langle c^\bullet_0(n), \dots, c^\bullet_{N-1}(n)\rangle$.

## Remarks

The source states the lemma as Lemma 4.3 (p. 478). Its proof says that the lossy step from $\langle q_{n-1}, \vec c^{\,\circ}(n-1)\rangle$ to $\langle q_n, \vec c^{\,\circ}(n)\rangle$ by $\alpha_n$ is easily checked with items (i)–(iii) of Claim 4.2 (p. 478).

The source states the lemma within the proof of Theorem 4, for a model over $\mathfrak F_h \times^\delta \mathfrak F_v$, where $\mathfrak F_h = \langle W_h, R_h\rangle$ is a frame for $L_h$, whose relation $R_h$ the source notes to be transitive and weakly connected, and $\mathfrak F_v = \langle W_v, R_v\rangle$ is a frame for $L_v$ (p. 475); the page states it for any two unimodal frames whose horizontal relation is transitive and weakly connected.

## Depends on

- [Counter machines with terminal states](../delta-products-with-a-k-component/counter-machines-with-terminal-states.md)
- [Delta-products of modal logics](../delta-products-of-modal-logics.md)
- [The grid formula for δ-products with a linear component](linear-grid-formula.md)
- [Grid generation in δ-products with a transitive and weakly connected horizontal component](grid-generation-with-a-linear-component.md)
- [Lossy and insertion-error counting in δ-product models with a linear component](linear-lossy-and-insertion-error-counting.md)
- [The run formula of a counter machine for a linear component](linear-run-formula-of-a-counter-machine.md)
- [Lossy runs of a counter machine along an instruction sequence](../delta-products-with-a-k-component/lossy-runs-of-counter-machines.md)
- [Insertion-error runs of a counter machine along an instruction sequence](../delta-products-with-a-k-component/insertion-error-runs-of-counter-machines.md)

## Proof depends on

- [Lossy and insertion-error counting in δ-product models with a linear component](linear-lossy-and-insertion-error-counting.md)
- [Horizontal next-time for persistent formulas along the grid of a linear component](horizontal-next-time-for-persistent-formulas.md)

## Sources

- C. Hampson, S. Kikot and A. Kurucz, *The decision problem of modal product logics with a diagonal, and faulty counter machines*, *Studia Logica* 104(3):455–486, 2016, [doi:10.1007/s11225-015-9647-7](https://doi.org/10.1007/s11225-015-9647-7); read in the publisher's open-access version, whose page numbers are used: Section 6, p. 478, Lemma 4.3, and pp. 478–479, its proof.
