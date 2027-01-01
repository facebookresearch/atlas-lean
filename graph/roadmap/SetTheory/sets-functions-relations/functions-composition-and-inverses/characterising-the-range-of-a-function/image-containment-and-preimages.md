# Image containment and preimages

Let $f:X\to Y$ be a function, $S\subseteq X$ and $A\subseteq Y$. Then

$$
f[S]\subseteq A\quad\Longleftrightarrow\quad S\subseteq f^{-1}[A].
$$

Here $f[S]$ is the direct image of $S$, and $f^{-1}[A]$ is the preimage of $A$.

## Sources

- Mathlib, [`Set.image_subset_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Image.lean#L415-L416).
