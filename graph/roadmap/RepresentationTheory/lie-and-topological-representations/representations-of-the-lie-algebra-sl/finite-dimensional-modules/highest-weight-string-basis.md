# The lowering string from a highest-weight vector in an irreducible module

Let $v$ be a highest-weight vector in a finite-dimensional irreducible complex $\mathfrak{sl}_2$-module $V$. Its weight is a nonnegative integer $n$. Put $w_j=F^jv/j!$ for $j\ge 0$. The vectors $w_0,\ldots,w_n$ are a basis of $V$, with $w_{n+1}=0$. On this basis,

$$
H w_j=(n-2j)w_j,\qquad Fw_j=(j+1)w_{j+1},\qquad E w_j=(n-j+1)w_{j-1}\quad(0\le j\le n),
$$

with $w_{-1}=0$. Here irreducible means nonzero with no proper nonzero invariant subspace.

## Depends on

- [A representation of the complex Lie algebra $\mathfrak{sl}_2$ in three operators](the-three-operators.md)
- [Highest-weight vectors for $\mathfrak{sl}_2$](highest-weight-vector.md)
- [Weights and weight spaces for $\mathfrak{sl}_2$](weight-space.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Basis of a vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/vector-space-basis.md)

## Proof depends on

- [Raising after repeated lowering on the kernel of $E$](raising-after-lowering.md)
- [Nilpotence and the weights in the kernel of the raising operator](the-kernel-of-the-raising-operator.md)
- [Kernels of pairwise coprime polynomials are independent over a finite set](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/kernels-lemma-for-coprime-polynomials/sup-indep-ker-aeval-of-pairwise-is-copri.md), for the independence of the eigenspaces at distinct string weights.

## Sources

- A. Kirillov, Jr., [*Introduction to Lie Groups and Lie Algebras*](https://www.math.stonybrook.edu/~kirillov/liegroups/liegroups.pdf), author-hosted book draft, §4.8, Lemma 4.57 with (4.7), p. 63, and Theorem 4.59 with (4.8) and its proof, p. 64 (the vectors $f^kv/k!$, their actions, both endpoints and the basis).
- B. Conrad, [*Representations of $\mathfrak{sl}_2$*](https://math.stanford.edu/~conrad/210CPage/handouts/sl2rep.pdf), Math 210C handout, Stanford University, §1, p. 1 (irreducibility); §2, Definition 2.2, p. 3, and §3, Theorem 3.1(1–3) and its proof, pp. 3–5 (a primitive vector has nonnegative integer weight $m$, the vectors $(X^-)^jv_0/j!$ with their actions, and, for irreducible $V$, that they span $V$).
- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, AMS (2011), §2.15, Problem 2.15.1(e–f), p. 38, for the length and basis of the lowering string; part (f) asks for the action matrices but does not display their entries.
