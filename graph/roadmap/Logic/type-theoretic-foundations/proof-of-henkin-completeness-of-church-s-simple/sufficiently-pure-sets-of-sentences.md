# Sufficiently pure sets of sentences

A set of sentences is sufficiently pure when, at every type, as many parameters as there are formulae of that type stay unused by it, so that they can serve as fresh witnesses.

**Definition.** Let $\Sigma$ be a [higher-order signature](../church-s-simple-type-theory/higher-order-signatures-and-sentences.md) and $\Phi$ a set of $\Sigma$-sentences. $\Phi$ is *sufficiently $\Sigma$-pure* if for every type $\alpha$ there is a set $P_\alpha \subseteq \Sigma_\alpha$ of parameters of the same cardinality as $\mathrm{wff}_\alpha(\Sigma)$ such that no element of $P_\alpha$ occurs in a sentence of $\Phi$.

## Depends on

- [Higher-order signatures and sentences](../church-s-simple-type-theory/higher-order-signatures-and-sentences.md)

## Proof depends on

None.

## Sources

- C. Benzmüller, C. E. Brown and M. Kohlhase, "Higher-order semantics and extensionality", *Journal of Symbolic Logic* 69(4) (2004), 1027–1088, <https://doi.org/10.2178/jsl/1102022211>, read in the copy on the third author's page, <https://kwarc.info/people/mkohlhase/papers/jslbbk04.pdf>: Definition 6.3 and the paragraph after it (p. 1064, sufficient purity, obtained in practice by adding spare parameters, and its use of the common cardinality of Remark 3.16).
