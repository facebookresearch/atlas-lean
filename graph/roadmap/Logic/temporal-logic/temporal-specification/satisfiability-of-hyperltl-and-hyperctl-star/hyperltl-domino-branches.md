# Successive input branches in the HyperLTL domino encoding

Let $i$ be the only input proposition, let $O$ be a finite set of output propositions not containing $i$, and assign traces over $\{i\}\cup O$ to distinct trace variables $\pi,\pi'$. Write $0$ for the absence of $i$ and $1$ for its presence. In the following HyperLTL formulas, $i_\pi$ tests the current input bit on $\pi$, $\mathbf G$ means always, $\mathbf X$ means next and $\mathbf U$ is strong until.

$$
\begin{aligned}
\mathrm{Rel}(\pi)&=\neg i_\pi\mathbin{\mathbf U}\mathbf G i_\pi,\\
\mathrm{Succ}(\pi,\pi')&=(\neg i_\pi\wedge\neg i_{\pi'})\mathbin{\mathbf U}
  (\mathbf G i_\pi\wedge\neg i_{\pi'}\wedge\mathbf X\mathbf G i_{\pi'}).
\end{aligned}
$$

At position zero, $\mathrm{Rel}(\pi)$ holds exactly when the input on $\pi$ is $0^k1^\omega$ for some $k\ge 0$. The formula $\mathrm{Succ}(\pi,\pi')$ holds exactly when the two inputs are $0^k1^\omega$ and $0^{k+1}1^\omega$, respectively, for a common $k\ge 0$. Neither test constrains the outputs.

## Depends on

- [HyperLTL](../hyperltl.md)
- [The always operator of LTL](../../linear-temporal-logic/always.md)

## Proof depends on

None.

## Sources

- B. Finkbeiner, C. Hahn, P. Lukert, M. Stenger and L. Tentrup, “Synthesis from Hyperproperties”, *Acta Informatica*, [December 2019](https://finkbeiner.groups.cispa.de/publications/2019-synthesis-from-hyperproperties/), doi:10.1007/s00236-019-00358-2, [authors' manuscript](https://finkbeiner.groups.cispa.de/_assets/paper.HAp3hHUA.pdf), Section 2, p. 4 (semantics), and Section 4.5, proof of Theorem 10, p. 14 (the relevance and successor tests and their input patterns).
