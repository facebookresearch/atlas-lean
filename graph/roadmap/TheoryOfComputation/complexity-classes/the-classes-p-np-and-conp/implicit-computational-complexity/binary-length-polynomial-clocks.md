# Polynomial clocks measured by binary input length

For every polynomial $p\in\mathbb N[X]$ there is a function $f_p(n:)$ in $\mathrm{BC}^{\pm}$ with one normal input and no safe inputs whose binary representation consists of exactly $p(|n|)$ ones. Here $|n|$ is binary length, with $|0|=0$; zero clock length gives the empty word, representing zero.

The constant-one clock returns $S_1(0)=1$, where $S_1$ is the binary successor appending a one. Addition of clocks concatenates their strings of ones. For $Xp(X)$, linear safe recursion on a first normal argument $u$ concatenates one copy of the clock for $p(|v|)$ per bit of $u$. Identifying the two normal arguments $u,v$ gives the required length $|n|p(|n|)$.

## Depends on

- [Linear safe recursion: the algebras BC⁻ and BC±](linear-safe-recursion-algebras.md)
- [Binary successors](bc-succ.md)
- [Constant zero](bc-zero.md)

## Proof depends on

None.

## Sources

- [A. S. Murawski and C.-H. L. Ong, *On an interpretation of safe recursion in light affine logic*, Theoretical Computer Science 318 (2004), 197–223](https://ora.ox.ac.uk/objects/uuid:1ecaf989-a3be-4dd6-9255-c5f3679209e4), Convention 2 (p. 199), Example 9 (p. 205) and Section 5.3, “Polynomials” (p. 215).
