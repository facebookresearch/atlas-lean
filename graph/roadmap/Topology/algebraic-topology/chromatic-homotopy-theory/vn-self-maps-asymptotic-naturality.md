# Periodic self-maps are natural after iteration

Fix a prime $p$ and an integer $n\ge 1$. Let $X$ and $Y$ be finite $p$-local spectra of type at least $n$. Suppose $f\colon\Sigma^aX\to X$ and $g\colon\Sigma^bY\to Y$ are $v_n$ self-maps with $a,b>0$. For every map $h\colon X\to Y$, there exist positive integers $r,s$ and a common degree $d=ra=sb$ such that

$$
h\circ f^r\simeq g^s\circ\Sigma^d h\colon\Sigma^dX\to Y.
$$

The powers are suspended composites, and the equality is up to stable homotopy. The exponents may depend on $h$ and on the chosen self-maps.

## Depends on

- [Chromatic type](chromatic-type.md)
- [Periodic self-map at a chromatic height](vn-self-map.md)

## Proof depends on

- [Periodic self-maps at the same height have common powers](vn-self-maps-common-powers.md)
- [Morava K-theory](morava-k-theory.md), for the field Künneth isomorphism.

## Proof

Let $DX$ be the stable dual of $X$. The function spectrum $Z=F(X,Y)$ is the finite spectrum $DX\wedge Y$, where $\wedge$ denotes the smash product. Precomposition by $f$ and postcomposition by $g$ define self-maps of $Z$ of degrees $a$ and $b$, respectively. By finite duality and the field Künneth isomorphism, their actions on Morava $K$-homology are induced by the action on the dual of the $X$ factor and by the action on the $Y$ factor, respectively. Both actions are invertible at height $n$ and nilpotent at the other heights. Also, $Z$ has type at least $n$ because its homology vanishes below height $n$.

Apply the common-powers lemma to these two self-maps of $Z$. Their powers are homotopic in a common degree $d$. Evaluate that homotopy on the $d$-fold suspension of the map from the $p$-local sphere into $Z$ representing $h$. The resulting equality is the asserted homotopy.

## Sources

- Jacob Lurie, [*The Periodicity Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture27.pdf), Lecture 27 (2010), Lemma 10, p. 3.
