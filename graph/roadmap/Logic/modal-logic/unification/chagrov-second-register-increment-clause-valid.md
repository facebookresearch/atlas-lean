# The second-register increment clause is valid in Chagrov's frame

**Lemma (Wolter and Zakharyaschev, §2, pp. 6–7, second increment clause and Lemma 2.4).** Let $P$ be a deterministic two-register Minsky program and let $\mathfrak a$ be a configuration from which reachability is undecidable. Suppose $P$ has an instruction that moves from state $t$ to state $u$, increasing the second register by one and leaving the first unchanged. In Chagrov's frame $\mathfrak F(P,\mathfrak a)$, the following implication is true at every world under every valuation:

$$
\mathsf E\varepsilon(t,\pi_1,\tau_1)\;\to\;\mathsf E\varepsilon(u,\pi_1,\tau_2).
$$

Here $\mathsf E$ means truth at some world of the same model. The configuration test $\varepsilon(t,\varphi,\psi)$ uses the state markers for $t$ and $t+1$ to pick out state $t$, and requires each register test $\varphi$ and $\psi$ to have a one-step witness but no two-step witness. The register selectors $\pi_1$ and $\tau_1$ can each select at most one world on the first and second register tracks, respectively. If $\tau_1$ selects the second-track world $a_l^2$ of index $l$, then $\tau_2$ holds at $a_{l+1}^2$ under the same valuation and nowhere else.

## Depends on

- [Chagrov's transitive configuration frame](../unification-and-admissibility/chagrov-configuration-frame.md)
- [The modal formula encoding a Minsky reachability query](../unification-and-admissibility/minsky-reachability-modal-formula.md)
- [The markers and selectors in Chagrov's frame](../unification-and-admissibility/chagrov-frame-markers-and-selectors.md)
- [Normal modal logics with the universal modality](../unification-and-admissibility/normal-modal-logics-with-the-universal-modality.md)

## Proof sketch

Fix a valuation for which the antecedent holds. As in the witness argument of Lemma 2.4, the state test and the two register selectors identify its witness as a configuration world $e(t,k,l)$, with $\pi_1$ true at the first-track world $a_k^1$ and $\tau_1$ true at $a_l^2$. Since $e(t,k,l)$ is in the frame, the configuration $(t,k,l)$ is reachable from $\mathfrak a$. Applying the instruction gives the reachable configuration $(u,k,l+1)$, so $e(u,k,l+1)$ is also in the frame. At the same valuation its register markers satisfy $\pi_1$ at $a_k^1$ and $\tau_2$ at $a_{l+1}^2$. The configuration test therefore holds at $e(u,k,l+1)$, giving the existential consequent.

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); [authors' accepted manuscript, March 2007, 19 pp.](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf), §2, p. 6 (configuration tests and selector behavior), and p. 7 (second-register increment clause and Lemma 2.4).
