# Complete invariant of a representation

Let $(\Omega_x)_{x\in\{0,1\}^*}$ be a family of sets. A representation is a surjection $\omega:\{0,1\}^*\to\bigcup_x\Omega_x$. A string-valued function $\nu$ on binary strings is a **complete invariant** for this representation if, whenever $\omega(z_0),\omega(z_1)\in\Omega_x$ for the same $x$,

$$
\nu(z_0)=\nu(z_1)\quad\Longleftrightarrow\quad\omega(z_0)=\omega(z_1).
$$

The output need not itself represent the input object. Requiring $\omega(\nu(z))=\omega(z)$ would ask for a normal form, not just a complete invariant.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Allender, J. A. Grochow, D. van Melkebeek, C. Moore and A. Morgan, [“Minimum Circuit Size, Graph Isomorphism, and Related Problems”](https://doi.org/10.1137/17M1157970), *SIAM Journal on Computing* 47(4), 2018, Definition 5.1 and the paragraph following it.
