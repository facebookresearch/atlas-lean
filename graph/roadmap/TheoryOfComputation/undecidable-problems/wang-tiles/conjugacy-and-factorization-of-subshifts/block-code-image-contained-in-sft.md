# Containment of a block-code image in an SFT is Σ⁰₁

Fix $d\ge 2$. The inputs are finite forbidden-pattern presentations of subshifts of finite type $X$ and $Y$ on $\mathbb Z^d$, over alphabets $A$ and $B$, and a local rule $f:A^V\to B$ with finite window $V\subseteq\mathbb Z^d$. Let $F$ be the induced map on configurations: $F(x)_z=f((x_{z+v})_{v\in V})$. Deciding whether $F(X)\subseteq Y$ is in $\Sigma^0_1$.

## Depends on

- [Subshifts of finite type on the lattice](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [Block codes and their local rules](../../../equivalence-of-models/cellular-automata/group-foundations/cellular-automata-on-groups.md)
- [The arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [Extensibility of a pattern from admissible blocks](extensibility-by-admissible-blocks.md)

## Proof idea

The proof searches for a radius $r>\max(r_F+r_Y,r_X)$, where $r_F$ is the radius of the local rule and $r_X,r_Y$ are the SFT radii. On every admissible $r$-block of $X$, the image must contain no forbidden pattern of $Y$ at its center.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type](https://doi.org/10.4230/LIPIcs.STACS.2013.490), *STACS 2013*, LIPIcs 20, §§1.1–1.2, p. 492 (radii and local rules), and §2, Lemma 4 and its proof, pp. 493–494.
