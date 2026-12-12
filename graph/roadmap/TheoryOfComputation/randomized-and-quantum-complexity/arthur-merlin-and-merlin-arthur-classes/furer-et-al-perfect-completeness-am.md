# Fürer–Goldreich–Mansour–Sipser–Zachos: perfect completeness for Arthur–Merlin games

Interactive proof systems can always be made perfectly complete: a verifier can be made to accept every true statement with probability one without losing soundness or the language recognized.

**Theorem (Fürer–Goldreich–Mansour–Sipser–Zachos, 1987–1989).** Call an interactive proof system for $L$ perfectly complete if for every $x \in L$ the honest prover makes the verifier accept with probability $1$. Every language that has an interactive proof system (with completeness $2/3$ and soundness $1/3$) has a perfectly complete interactive proof system with soundness at most $1/3$; for bounded-round Arthur–Merlin systems the transformation keeps the number of rounds bounded. In contrast, a language has an interactive proof with perfect soundness if and only if it is in $\mathrm{NP}$.

## Expansion

For Arthur–Merlin games, amplify the error to $2^{-m}$ and let Merlin send shifts $z_1, \dots, z_m$ before Arthur's coins, so that for $x \in L$ every random string lands in some shifted set of accepting coins, as in Lautemann's proof that $\mathrm{BPP} \subseteq \Sigma_2^p$. For general private-coin interactive proofs, Goldreich, Mansour and Sipser first transform to public coins with a random selection protocol and then apply the shifting argument round by round.

Key unstated prerequisites needed before this node is ready for formalization:

- Lautemann's covering argument with random shifts of a dense set of strings.
- Public-coin simulation of private-coin interactive proofs.

## Depends on

- [MA is contained in AM](ma-subset-am.md)

## Proof depends on

- [MA is contained in AM](ma-subset-am.md)

## Sources

- O. Goldreich, Y. Mansour and M. Sipser, "Interactive proof systems: Provers that never fail and random selection", 28th Annual Symposium on Foundations of Computer Science (FOCS 1987), 449–461, [doi:10.1109/SFCS.1987.35](https://doi.org/10.1109/SFCS.1987.35) (main theorem, stated in the abstract and Section 1); M. Fürer, O. Goldreich, Y. Mansour, M. Sipser and S. Zachos, "On completeness and soundness in interactive proof systems", Advances in Computing Research 5 (1989), 429–442 (bounded-round case).
