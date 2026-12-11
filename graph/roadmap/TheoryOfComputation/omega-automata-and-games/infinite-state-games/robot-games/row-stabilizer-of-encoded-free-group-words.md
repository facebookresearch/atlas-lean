# A row vector detects identity on the encoded word subgroup

Let $F$ be free on $z_1,\ldots,z_\ell$. Define the homomorphism $h:F\to\mathrm{SL}(2,\mathbb Z)$ by $h(z_i)=C^i D C^{-i}$ for $1\le i\le\ell$, where

$$
C=\begin{pmatrix}1&2\\0&1\end{pmatrix},\qquad D=\begin{pmatrix}1&0\\2&1\end{pmatrix}.
$$

For a word $w\in F$, the row vector $(1,0)$ satisfies $(1,0)h(w)=(1,0)$ if and only if $w$ is the identity of $F$. The matrices under consideration are the images $h(w)$.

## Depends on

- [Free group](../../../../GroupTheory/free-groups/free-group.md)

## Proof depends on

- [Encoding a finite group alphabet with two generators](binary-encoding-of-a-free-group.md)
- [A free subgroup of rank two in SL(2, Z)](../../../../Geometry/geometric-group-theory/ping-pong-and-free-subgroups/free-subgroup-of-sl2z.md)

## Sources

- V. Halava, T. Harju, R. Niskanen and I. Potapov, [“Weighted automata on infinite words in the context of Attacker–Defender games”](https://doi.org/10.1016/j.ic.2017.05.001), *Information and Computation* 255 (2017), 27–44, [journal manuscript](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), §4.3, proof of Theorem 12 (matrix monomorphism and the stabilizer on its encoded image); compare [arXiv:1411.4796v3](https://arxiv.org/abs/1411.4796v3), Appendix B, proof of Theorem 8.
- P. C. Bell and I. Potapov, [“On the Computational Complexity of Matrix Semigroup Problems”](https://doi.org/10.3233/FI-2012-663), *Fundamenta Informaticae* 116 (2012), 1–13, proof of Corollary 3 (the zero upper-right entry on the encoded image).
