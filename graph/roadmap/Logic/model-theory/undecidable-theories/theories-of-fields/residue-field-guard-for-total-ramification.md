# A residue-field guard for totally ramified extensions

Fix a prime $p$. For each finite extension $K/\mathbb Q_p$, take the normalized additive valuation $v_K$ and choose a group homomorphism $s_K:\mathbb Z\to K^\times$ with $v_K(s_K(n))=n$ for every $n\in\mathbb Z$. Set $v_K(0)=\infty$ and $s_K(\infty)=0$. Use the three-sorted language with ring operations and constants on $K$ and on the residue field $k_K=\{x\in K:v_K(x)\ge0\}/\{x\in K:v_K(x)>0\}$; the symbols $0,+,<,\infty$ on $\mathbb Z\cup\{\infty\}$, with $\infty$ largest and absorbing for addition; and symbols for $v_K$, $s_K$, and the residue map, which is set to zero on elements of negative valuation. Let $G_p$ be the residue-sort sentence $\forall y\,\bigvee_{i=0}^{p-1}(y=\underline i)$, where $\underline i$ is the sum of $i$ copies of the residue-field unit, with empty sum zero. Given an existential-universal sentence $\varphi$ in this language, the implication $G_p\to\varphi$ can effectively be put in existential-universal form. It holds in all but finitely many finite extensions of $\mathbb Q_p$ if and only if $\varphi$ holds in all but finitely many totally ramified extensions, those with $v_K(p)=[K:\mathbb Q_p]$. Both families are counted up to $\mathbb Q_p$-isomorphism, with the chosen cross-section on each representative.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [The field of p-adic numbers](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/p-adic-numbers.md)

## Proof depends on

None.

## Sources

- Konstantinos Kartas, "An undecidability result for the asymptotic theory of p-adic fields", Annals of Pure and Applied Logic 174(2):103203 (2023), doi:10.1016/j.apal.2022.103203; arXiv:2105.03771v4, Section 4.3, proof of Theorem A, p. 12.
