# Encoding a length-preserving derivation by a direct and codirect solution

The reduction in Karandikar and Schnoebelen's Theorem 20 starts with a length-preserving semi-Thue system $\Delta$ and regular languages $P_1,P_2$. For the construction the authors assume, without loss of generality, that $\varepsilon\notin P_1$ and ask for a **positive even** number of rewrite steps. This is more specific than the reachability problem used as the hardness premise, which allows zero or more steps.

The target instance has two word morphisms $u,v$ and a regular language $R$. It encodes a derivation by alternating words that encode individual rewrite steps with filler words. The source's correctness property (CP) requires both directions: there are $x\in P_1$ and $y\in P_2$ with a positive even-length derivation from $x$ to $y$ if and only if some $\sigma\in R$ satisfies $u(\tau)\sqsubseteq v(\tau)$ and $u(\tau')\sqsubseteq v(\tau')$ for every cut $\sigma=\tau\tau'$. Here $\sqsubseteq$ means scattered subword embedding.

## Expansion

Separate the passage to normalized reachability instances from the construction for (CP). For the latter, specify the morphisms, the regular language of encodings, and how to read a derivation back from a solution. The unrestricted reachability predicate and the even-step predicate are not the same input specification.

## Depends on

- [One-step rewriting](../string-rewriting-systems/step.md)
- [Derivations in a string rewriting system](../string-rewriting-systems/derives.md)
- [The regular Post embedding problem](regular-post-embedding.md)

## Proof depends on

None.

## Sources

- P. Karandikar and Ph. Schnoebelen, [“Generalized Post Embedding Problems”](https://doi.org/10.1007/s00224-014-9561-9), *Theory of Computing Systems* 56 (2015), 697–716. [arXiv:1109.1691v4](https://arxiv.org/abs/1109.1691v4), §7, pp. 11–14, proof of Theorem 20: the reachability problem on p. 11, the normalization and (CP) on p. 12, and the verification on pp. 12–14.
