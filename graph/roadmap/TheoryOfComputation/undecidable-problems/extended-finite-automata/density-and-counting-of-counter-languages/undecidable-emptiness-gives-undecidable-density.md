# Undecidable emptiness gives undecidable density

For a family of languages closed under right marked concatenation with regular languages, deciding density is at least as hard as deciding emptiness.

**Lemma.** Let $\mathcal L$ be a family of languages with an undecidable emptiness problem that is effectively closed under right marked concatenation with regular languages, in the sense of [right marked concatenation](right-marked-concatenation.md). Then it is undecidable, given $L \in \mathcal L$, whether $L$ is dense.

## Proof sketch

Let $L \in \mathcal L$ be given over $\Sigma$, let $\$ \notin \Sigma$ and put $\Sigma' = \Sigma \cup \{\$\}$. The language $L' = L\$(\Sigma')^*$ lies in $\mathcal L$, and it is dense exactly when $L$ is nonempty.

If $L = \emptyset$ then $L' = \emptyset$, which is not dense: no word is an infix of a word of the empty language. If $w \in L$ then $w\$(\Sigma')^* \subseteq L'$, and every $v \in (\Sigma')^*$ is an infix of $w\$v \in L'$, so $\mathrm{inf}(L') = (\Sigma')^*$ and $L'$ is dense. A decision procedure for density would therefore decide emptiness on $\mathcal L$.

## Remarks

The source states the closure hypothesis without the effectiveness proviso, and uses it in that effective form: the proof passes from a presentation of $L$ to one of $L\$(\Sigma')^*$ in the same family.

## Depends on

- [Right marked concatenation](right-marked-concatenation.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)

## Proof depends on

None.

## Sources

- O. H. Ibarra and I. McQuillan, "On the density of languages accepted by Turing machines and other machine models", *Journal of Automata, Languages and Combinatorics* 23:189–199, 2018, doi:[10.25596/jalc-2018-189](https://doi.org/10.25596/jalc-2018-189); numbering of the version arXiv:1903.03018v1: Proposition 7 and its proof.
