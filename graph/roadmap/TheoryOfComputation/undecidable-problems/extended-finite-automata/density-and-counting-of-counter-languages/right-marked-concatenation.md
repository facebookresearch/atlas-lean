# Right marked concatenation

The right marked concatenation of a language with another separates the two by a symbol that does not occur in the first.

**Definition.** Let $L \subseteq \Sigma^*$, let $\$ \notin \Sigma$ and let $R \subseteq (\Sigma \cup \{\$\})^*$. The *right marked concatenation* of $L$ with $R$ is

$$
L\$R = \{ u\$v : u \in L,\ v \in R \}.
$$

The marker $\$$ is not a letter of $L$, though it may be a letter of $R$.

A family $\mathcal L$ of languages is *closed under right marked concatenation with regular languages* if $L\$R \in \mathcal L$ for every $L \in \mathcal L$ over an alphabet $\Sigma$, every $\$ \notin \Sigma$ and every regular $R \subseteq (\Sigma \cup \{\$\})^*$.

For a family presented by a class of machines, say that it is *effectively closed under right marked concatenation with regular languages* if, in addition, a machine of the class for $L\$R$ can be computed from a machine of the class for $L$ and a finite automaton for $R$. The reduction in [Undecidable emptiness gives undecidable density](undecidable-emptiness-gives-undecidable-density.md) uses the closure in this effective form.

## Depends on

None.

## Proof depends on

None.

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23:189–199, 2018, doi:[10.25596/jalc-2018-189](https://doi.org/10.25596/jalc-2018-189); numbering of the version arXiv:1903.03018v1: Section 3, the sentence defining right marked concatenation before Proposition 7.
