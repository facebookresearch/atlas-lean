# A two-variable asynchronous HyperLTL sentence for counter-machine recurrence

Let $M=(Q,\Delta,\delta_{\mathrm{init}},\delta_{\mathrm{rec}})$ be a nondeterministic machine with two natural-number counters. The control states form a finite set $Q$, and

$$
\Delta\subseteq Q\times(\{\mathrm{inc},\mathrm{dec},\mathrm{if\_zero}\}\times\{1,2\})\times Q.
$$

The initial and recurrent transitions belong to $\Delta$. Assume $\delta_{\mathrm{init}}$ increments counter 1 and ends at state $r$. Use the [segment alphabet](counter-machine-configuration-segment.md) $AP=\Delta\cup\{c_1,c_2,\#,\mathit{beg},\mathit{pad}\}$ with five fresh, distinct markers.

The sentence is

$$
\varphi_M=\exists x_1\,\exists x_2\,\mathsf E\psi_M.
$$

Here $\exists x_1$ and $\exists x_2$ range over the given set of traces over $2^{AP}$. The modality $\mathsf E$ selects a fair trajectory: both pointers start at zero, a nonempty subset advances by one at each step, and each pointer advances infinitely often. Reading $i$ records the successive letters under the pointer of $x_i$, including repetitions. Write $p[x_i]$ for membership of $p\in AP$ in the current letter. The operators $\mathsf X$, $\mathsf F$ and $\mathsf G$ mean next, eventually and always in trajectory time.

The quantifier-free matrix $\psi_M$ is the conjunction of the following tests:

- **Segments.** On each reading let $B$ test for a letter $\{\mathit{beg},\delta\}$ with $\delta\in\Delta$, $P$ for $\{\mathit{pad}\}$, and $C$ for a subset of $\{c_1,c_2,\#\}$ containing at least one counter marker. Require $B\land\mathsf G\mathsf F B$. At every step, $B$ must be followed by $P$ or by $C$ with $\#$ present; $P$ by $P$ or $B$; and $C$ by $P$ or by $C$ with the truth value of $\#$ reversed. At a $C$ letter, each absent counter marker must remain absent at the next step.
- **Initial pair.** On reading 1 require $\delta_{\mathrm{init}}$ at time zero, followed immediately by $P$ (counters $(0,0)$). At the first $B$ strictly after time zero require a transition with source $r$, followed by one letter containing $c_1$ but not $c_2$ and then by $P$ (counters $(1,0)$).
- **Recurrence.** Require $\mathsf G\mathsf F\,\delta_{\mathrm{rec}}[x_1]$.
- **Alignment.** Apply the [one-segment shift test](shifted-segment-alignment.md) with $b_i$ the test $B$ on reading $i$.
- **Steps.** Require $\mathsf X\mathsf G((b_1\land b_2)\to S_M)$, where $S_M$ is the disjunction over pairs of labels in $\Delta$ of their occurrence on readings 1 and 2, respectively, conjoined with the [aligned successor test](aligned-counter-successor-test.md) for that pair, including the control-state match.

## Depends on

- [Asynchronous HyperLTL](asynchronous-hyperltl.md)
- [Segment code for a two-counter configuration](counter-machine-configuration-segment.md)
- [Temporal test for one-segment-shifted alignment](shifted-segment-alignment.md)
- [Temporal test for a machine step between aligned segments](aligned-counter-successor-test.md)

## Proof depends on

None.

## Sources

- L. Bozzelli, A. Peron and C. Sánchez, *Expressiveness and Decidability of Temporal Logics for Asynchronous Hyperproperties*, CONCUR 2022, LIPIcs 243, article 27, doi:10.4230/LIPIcs.CONCUR.2022.27; arXiv:2207.02956v1, §3.1, pp. 5–8 (fair trajectories, machines and Theorem 3.6), and Appendix 7.3, pp. 20–22 (the five requirements on the readings, including the first successor as specified in words on p. 21).
