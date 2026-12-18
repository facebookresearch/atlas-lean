# Prefix-count characterization of letter transfer on shadowy words

**Lemma.** Let $\mathit{wht}, \mathit{shdw} \in \mathrm{AP}$ be distinct atomic propositions, let $\sigma, \tilde\sigma \in \mathrm{AP} \setminus \{\mathit{wht}, \mathit{shdw}\}$ be distinct, and let $w$ be a [shadowy word](shadowy-word.md) in which only white (even) positions may be labelled with $\sigma$ and only shadow (odd) positions may be labelled with $\tilde\sigma$. Write $\#_\varphi(p) = |\{j < p : w, j \models \varphi\}|$ as in [LTL with percentage operators](../ltl-with-percentage-operators.md). Then the condition

$$
\forall p < |w|\text{ even}:\quad w, p \models \sigma \iff w, p + 1 \models \tilde\sigma
$$

holds if and only if both of the following hold:

1. at the last white position $p = |w| - 2$, $w, p \models \sigma \iff w, p + 1 \models \tilde\sigma$;
2. at every white position $p < |w|$, $\#_{\mathit{wht} \wedge \sigma}(p) = \#_{\mathit{shdw} \wedge \tilde\sigma}(p)$.

## Depends on

- [LTL with percentage operators](../ltl-with-percentage-operators.md)
- [Shadowy words](shadowy-word.md)

## Proof depends on

None.

## Sources

- Bartosz Bednarczyk and Jakub Michaliszyn, "'Most of' leads to undecidability: Failure of adding frequencies to LTL", in *Foundations of Software Science and Computation Structures (FoSSaCS 2021)*, Lecture Notes in Computer Science 12650, Springer, 2021, pp. 82–101, [doi:10.1007/978-3-030-71995-1_5](https://doi.org/10.1007/978-3-030-71995-1_5); full version [arXiv:2007.01233v4](https://arxiv.org/abs/2007.01233v4): Section 3, Lemma 1, p. 87 (Claim 3.4 and its proof in Section 3 of arXiv:2007.01233v4).
