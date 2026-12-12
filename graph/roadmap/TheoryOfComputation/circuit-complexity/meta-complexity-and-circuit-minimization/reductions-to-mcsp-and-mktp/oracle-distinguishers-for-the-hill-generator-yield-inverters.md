# Oracle distinguishers for the HILL generator yield oracle inverters

Let $f(y,x)$ be computable uniformly in time polynomial in $|x|$ and length-preserving for every fixed $y$: $f_n(y,\cdot) : \{0,1\}^n \to \{0,1\}^n$ for every $n$ and $y$. Håstad, Impagliazzo, Levin and Luby construct, from a function $g : \{0,1\}^n \to \{0,1\}^n$, a generator $G^{\mathrm{HILL}}_g : \{0,1\}^n \to \{0,1\}^{2n}$ computable in polynomial time given oracle access to $g$.

**Theorem.** For every oracle $L$, polynomial-time probabilistic [oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md) Turing machine $M$ and polynomial $p$, there are a polynomial-time probabilistic oracle Turing machine $N$ and a polynomial $q$ such that for every $n$ and $y$: if

$$\Bigl|\Pr_{r \in U_{2n},\, s}[M^L(y, r, s) = 1] - \Pr_{x \in U_n,\, s}[M^L(y, G^{\mathrm{HILL}}_{f_n(y,\cdot)}(x), s) = 1]\Bigr| \ge \frac{1}{p(n)},$$

then

$$\Pr_{x \in U_n,\, s}[f(y, N^L(y, f(y, x), s)) = f(y, x)] \ge \frac{1}{q(n)}.$$

Here $U_m$ is the uniform distribution on $\{0,1\}^m$, and $s$ denotes the internal coin flips of the probabilistic machine.

## Remarks

The source's claims beyond the statement above. Allender et al. write: "Theorem 24 states that if there exists a distinguisher with access to an oracle $L$ that distinguishes the output of $G^{\mathrm{HILL}}_f$ from the uniform distribution, then oracle access to $L$ suffices to invert $f$ on a nonnegligible fraction of the inputs." (Section 5).

## Expansion

A good expansion defines the generator $G^{\mathrm{HILL}}_g$ from $g$ as Håstad, Impagliazzo, Levin and Luby do, with its polynomial-time computability given oracle access to $g$, and proves their reduction from a distinguisher to an inverter. That reduction is black-box: the inverter $N$ uses the distinguisher $M$ only as a subroutine and $f$ only through evaluations. A good expansion therefore also shows that the reduction holds relative to every oracle $L$, as the theorem asserts.

## Depends on

- [Polynomial time with an oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md)

## Sources

- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, Detlef Ronneburger, "Power from Random Strings", *SIAM Journal on Computing* 35(6), 2006, https://doi.org/10.1137/050628994; read in ECCC TR02-028 revision 1 (May 16, 2002), <https://eccc.weizmann.ac.il/report/2002/028/revision/1/>, whose numbering the locators follow: Section 5, Theorem 24 ("The result in [HILL99] can be stated as follows"), with the length-preserving convention stated before it.
- J. Håstad, R. Impagliazzo, L. A. Levin and M. Luby, "A pseudorandom generator from any one-way function", *SIAM Journal on Computing* 28(4) (1999), 1364–1396, https://doi.org/10.1137/S0097539793244708; the original construction and reduction, cited by Allender et al.; not read.
