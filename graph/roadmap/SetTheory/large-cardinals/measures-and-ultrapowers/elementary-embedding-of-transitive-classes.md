# Elementary embedding of transitive classes

Work in von Neumann–Gödel–Bernays class theory. Let $M$ and $N$ be transitive classes that satisfy ZF, and let $j\colon M\to N$ be a class function. Then $j$ is an *elementary embedding* if it is

- *$\Delta_0$-elementary*: $\varphi(x_1,\dots,x_n)\leftrightarrow\varphi(j(x_1),\dots,j(x_n))$ for every [$\Delta_0$ formula](../../axiomatic-set-theory/transitive-models-and-absoluteness/delta-zero-absoluteness.md) $\varphi$ of set theory and all $x_1,\dots,x_n\in M$; and
- *cofinal*: every element of $N$ belongs to $j(x)$ for some $x\in M$, that is, $N=\bigcup_{x\in M}j(x)$.

The embedding $j$ is *trivial* if $M=N$ and $j$ is the identity, and *nontrivial* otherwise. For $M=N=V$, the universe of sets, this defines what it means for an elementary embedding $j\colon V\to V$ to be nontrivial. With these conventions the existence of such an embedding is expressed by a single assertion of the class theory, with $j$ as a class.

## Depends on

- [Relativization and transitive models of set theory](../../axiomatic-set-theory/transitive-models-and-absoluteness/relativization-and-transitive-models.md)
- [Δ₀ formulas are absolute for transitive classes](../../axiomatic-set-theory/transitive-models-and-absoluteness/delta-zero-absoluteness.md)

## Proof depends on

None for the definition.

## Remarks

The convention is justified by [Gaifman's elementarity lemma](../../axiomatic-set-theory/transitive-models-and-absoluteness/gaifman-elementarity-lemma.md): a $\Delta_0$-elementary cofinal embedding whose domain satisfies ZF preserves every formula of set theory.

## Sources

- J. D. Hamkins, G. Kirmayer and N. L. Perlmutter, *Generalizations of the Kunen inconsistency*, Annals of Pure and Applied Logic 163 (2012), no. 12, 1872–1890, [doi:10.1016/j.apal.2012.06.001](https://doi.org/10.1016/j.apal.2012.06.001); [author version](https://arxiv.org/abs/1106.1951v2), §1: the definition of a cofinal embedding before Lemma 2, and the conventions paragraph after Lemma 3 (elementary embeddings of transitive proper class models of ZF, trivial and nontrivial embeddings).
