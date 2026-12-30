# Factorization of multidimensional SFTs is Σ⁰₃-complete

Fix an integer $d\ge 2$. Present SFTs $X\subseteq A^{\mathbb Z^d}$ and $Y\subseteq C^{\mathbb Z^d}$ by finite forbidden-pattern lists on nonempty finite alphabets, using an effective coding with decidable validity. Empty SFTs are allowed. For $r\ge 0$, write $B_r=[-r,r]^d\cap\mathbb Z^d$. Say that $X$ factors onto $Y$ if there exist a radius $r$ and a local table $f:A^{B_r}\to C$ such that the global block code $F$ given by $F(x)_z=f((x_{z+u})_{u\in B_r})$ has $F(X)=Y$.

**Theorem.** The set of ordered pairs of SFT presentation codes $(X,Y)$ such that $X$ factors onto $Y$ is $\Sigma^0_3$-complete under computable many-one reductions.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](../aperiodic-domino-problem/subshifts-and-the-aperiodic-domino-problem.md)
- [Arithmetical class $\Sigma_n$](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)

## Proof depends on

- [A block-code image is contained in an SFT exactly when a finite test succeeds](sft-block-image-inside-target.md)
- [Containment of an SFT in a block-code image is Π⁰₂](sft-target-inside-block-image.md)
- [The cofiniteness index set is Σ⁰₃-complete](../../../degrees-and-hierarchies/arithmetical-hierarchy/cofiniteness-index-set-is-sigma03-complete.md)

## Expansion

For the upper bound, existentially choose the radius and code table. The inclusion $F(X)\subseteq Y$ has a finite witness, which can be put in the same leading existential block. The remaining condition $Y\subseteq F(X)$ is $\Pi^0_2$. This gives an existential–universal–existential formula with decidable matrix.

For hardness in dimension two, reduce from machines $M$ whose halting domain in $\mathbb N$ is cofinite. The construction of arXiv §3.2 uses a sparse grid SFT $T$ with a unique corner-bearing grid, denoted $\alpha$, up to translation. A shift with $T$-structure keeps the grid and adds symbols only along grid lines and at their crossings. The consequence of Lemma 3.7 used here is that under a radius-$r$ factor map between such shifts, any output with an $\alpha$ grid must have an $\alpha$ preimage, and the two horizontal corner positions differ by at most $r$ in the sup norm.

The intermediate shift $Z_M$ has white and blue grid diagonals, with at most one transition from white to blue; the transition is allowed only where the grid grows. A first blue diagonal encodes an input by its length, and the blue region carries the computation on that input, with a halting state forbidden. Thus a corner-bearing blue configuration on an input exists exactly when the machine does not halt on it. Larger inputs start farther from the corner. The all-white corner-bearing configuration has no computation. In $X_M$, the computation region carries an extra constant bit, and an additional all-red grid carries no computation. In $Y_M$, the bit instead labels the horizontal corner, in both the computational and all-white cases.

If only finitely many inputs do not halt, a single finite corner window can see the start of every computation that occurs in a corner-bearing configuration. Erase the blue decoration everywhere except that the corner reads its bit from the visible computation. Send the all-white grid to the all-white grid with corner bit $0$, and recolor the all-red grid white with corner bit $1$. The rule copies the grid and the undecorated computation data elsewhere. Every computational target has a source with the required blue bit, and every target without a corner has a preimage by choosing the blue decoration and then erasing it. The two computation-free corner labels are supplied by the white and red grids. This is a factor map.

If infinitely many inputs do not halt, suppose a radius-$r$ factor map exists. For each bit $b\in\{0,1\}$, take the distinct computational targets of bit $b$ on an increasing sequence of such inputs, with their horizontal corners at the origin. Their preimages have corners within $B_r$ by Lemma 3.7. Up to translation, only finitely many source configurations have bounded input, or are all-white or all-red. Since the targets are distinct and the preimage corners lie in a fixed finite box, the preimages must eventually have arbitrarily large input. For each bit, pass to a subsequence with fixed preimage corner position and translate those preimages to put their corners at the origin. The two normalized sequences converge to the same all-white source configuration: the computation and its blue bit move beyond every fixed window. Their images converge to translates of the all-white targets with bits $0$ and $1$, respectively. This is impossible for a continuous, shift-equivariant block code, since the two target limits cannot be translates of one another: translation does not change the label of a corner. The finite rules defining $X_M$ and $Y_M$ are computable from $M$.

For $d>2$, lift each planar SFT by imposing equality between neighboring symbols in every extra coordinate direction. A planar factor code induces a code of the lifts by using only the first two coordinates. Conversely, on lifted configurations a $d$-dimensional code window is determined by its planar projection, so a factor code of the lifts induces a planar factor code by restriction to the first two coordinates. The lift is effective and preserves the answer in both directions.

## Remarks

For a fixed target containing only one uniform configuration, factorization is equivalent to nonemptiness of $X$ and is $\Pi^0_1$-complete. For a fixed empty target, it is equivalent to emptiness of $X$ and is $\Sigma^0_1$-complete. Requiring mutually inverse maps instead gives [conjugacy to a fixed SFT](fixed-sft-conjugacy-is-sigma01-complete.md).

The section and result numbers refer to the unrefereed arXiv version; a revised version appeared at STACS 2013.

## Sources

- Emmanuel Jeandel and Pascal Vanier, [*Hardness of Conjugacy and Factorization of multidimensional Subshifts of Finite Type*](https://arxiv.org/html/1204.4988v1) (2012), Theorem 0.2, §1.2, Theorems 3.1–3.3, Lemmas 3.4–3.5, Definition 3.6, Lemma 3.7, and Theorem 3.8 and its proof (especially Figure 5).
- Emmanuel Jeandel and Pascal Vanier, [*Hardness of Conjugacy, Embedding and Factorization of multidimensional Subshifts of Finite Type*](https://doi.org/10.4230/LIPIcs.STACS.2013.490), STACS 2013, pp. 490–501.
