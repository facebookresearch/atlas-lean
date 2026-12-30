# The zero-branch clauses are valid in Chagrov's frame

**Lemma (Wolter and Zakharyaschev, §2, pp. 6–7, zero-branch clauses and Lemma 2.4).** Let $P$ be a deterministic two-register Minsky program and let $\mathfrak a$ be a configuration from which reachability is undecidable. Suppose the instruction at state $t$ tests register $i\in\{1,2\}$ and, if it is zero, moves to state $v$ without changing either register. The corresponding implication below is true at every world of Chagrov's frame $\mathfrak F(P,\mathfrak a)$ under every valuation:

$$
\begin{aligned}
\mathsf E\varepsilon(t,\alpha_0^1,\tau_1)&\;\to\;\mathsf E\varepsilon(v,\alpha_0^1,\tau_1) &&\text{if } i=1,\\
\mathsf E\varepsilon(t,\pi_1,\alpha_0^2)&\;\to\;\mathsf E\varepsilon(v,\pi_1,\alpha_0^2) &&\text{if } i=2.
\end{aligned}
$$

Here $\mathsf E$ asserts truth at some world of the same model, and $\varepsilon$ tests for the specified state and for the two register markers, each of which must have a one-step witness but no two-step witness. The variable-free marker $\alpha_0^i$ holds exactly at $a_0^i$, the zero-index world of track $i$. The selector $\pi_1$ can select at most one first-track world and $\tau_1$ at most one second-track world.

## Depends on

- [Chagrov's transitive configuration frame](../unification-and-admissibility/chagrov-configuration-frame.md)
- [The modal formula encoding a Minsky reachability query](../unification-and-admissibility/minsky-reachability-modal-formula.md)
- [The markers and selectors in Chagrov's frame](../unification-and-admissibility/chagrov-frame-markers-and-selectors.md)
- [Normal modal logics with the universal modality](../unification-and-admissibility/normal-modal-logics-with-the-universal-modality.md)

## Proof sketch

Fix a valuation and suppose the antecedent of the applicable clause holds. The configuration-witness argument of Lemma 2.4 identifies its witness as a world $e(t,k,l)$ for a reachable configuration $(t,k,l)$. If the instruction tests register 1, its marker forces $k=0$ and $\tau_1$ selects $a_l^2$. If it tests register 2, its marker forces $l=0$ and $\pi_1$ selects $a_k^1$. In either case the zero branch reaches $(v,k,l)$, so $e(v,k,l)$ belongs to the frame. The same two register tests hold at its register markers under the original valuation, and its state is $v$. Thus $e(v,k,l)$ witnesses the consequent.

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); [authors' accepted manuscript, March 2007, 19 pp.](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf), §2, p. 6 (zero markers and configuration tests), and p. 7 (zero branches of the decrement clauses and Lemma 2.4).
