# Seven-pair Post correspondence with nonempty binary words is undecidable

Given seven pairs $(u_i,v_i)$ of nonempty binary words, it is undecidable whether there are $t\geq 1$ and indices $i_1,\ldots,i_t\in\{1,\ldots,7\}$ for which

$$
u_{i_1}\cdots u_{i_t}=v_{i_1}\cdots v_{i_t}.
$$

## Depends on

- [The Post correspondence problem](../../../../undecidable-problems/post-correspondence-problem/pcp.md)
- [Instances with nonempty words](../../../../undecidable-problems/post-correspondence-problem/nonempty-words.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A three-rule semi-Thue system has an undecidable individual word problem](../../../../undecidable-problems/string-rewriting-systems/a-three-rule-semi-thue-system-has-undecidable.md)
- [Claus’s theorem for accessibility and nonerasing correspondence instances](claus-accessibility-implication.md)
- [The unary code of an injective indexing is uniquely decodable](../../../../undecidable-problems/post-correspondence-problem/unary-hom-injective.md)

## See also

- [The Post correspondence problem for seven-tile Claus instances](../../../../undecidable-problems/post-correspondence-problem/pcp-is-undecidable-for-claus-instances-of-size-7.md)

## Sources

- J. Cassaigne and F. Nicolas, [“On the decidability of semigroup freeness”](https://doi.org/10.1051/ita/2012010), *RAIRO – Theoretical Informatics and Applications* 46 (2012), 355–399, [§7.1, pp. 388–389](https://www.numdam.org/item/10.1051/ita/2012010.pdf): Definition 7.3 and the convention on binary coding, Theorems 7.5 and 7.8, Definition 7.7 (nonempty letter images), and Corollary 7.9 (undecidability already on those seven-tile instances).
- F. Nicolas, [“(Generalized) Post Correspondence Problem and semi-Thue systems”](https://arxiv.org/abs/0802.0726), Corollary 3: the explicit erasement-free statement.
