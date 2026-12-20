# Polynomial-time normalization in light affine logic

Fix a closed light affine term $t$ of type $\mathrm{BINT}\multimap §^k\mathrm{BINT}$, for $k\ge 0$, representing a numeric function $f$. There is a polynomial $p_t$ such that, for every input $n$, the erased application of $t$ to the binary numeral $\bar n$ can be reduced to cut-free form in at most $p_t(|n|)$ time. Here $|n|$ is the bit length, including $|0|=0$. The cut-free erasure at result type $§^k\mathrm{BINT}$ determines $f(n)$.

For the intuitionistic light affine proof nets used to compute, the corresponding strategy takes a number of rewrites polynomial in the number of nodes at each fixed maximum box depth. The depth of a node counts its enclosing boxes. The numeric application fixes the program before the input varies; it does not assert a common time bound for all programs or every possible order of reductions.

## Depends on

- [Typing in second-order light affine logic](light-affine-typing.md)
- [Light affine representation of a numeric function with normal and safe arguments](light-affine-representation-of-sorted-numeric-functions.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Section 2, Theorem 5(i) and the paragraph immediately after Theorem 5 (pp. 202–203): normalization of erasures and its application to binary numerals.
- [J.-Y. Girard, *Light linear logic*, Information and Computation 143 (1998), 175–204, author’s copy](https://girard.perso.math.cnrs.fr/LLL.pdf), Section 3.3, Theorem 3 and the following paragraph: the light **linear** result concerns lazy sequents of bounded net depth; a binary numeral argument has depth one.
- [A. Asperti, *Light affine logic*, LICS 1998](https://doi.org/10.1109/LICS.1998.705666); [A. Asperti and L. Roversi, *Intuitionistic Light Affine Logic* (2002)](https://doi.org/10.1145/504077.504081), complexity bound for normalization of intuitionistic light affine proof nets.
