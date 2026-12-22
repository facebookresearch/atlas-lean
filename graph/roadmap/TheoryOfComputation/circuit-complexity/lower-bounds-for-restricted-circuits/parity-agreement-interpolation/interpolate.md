# Low-degree interpolation on a parity agreement set

On the Boolean sign cube in $\mathbb F_3^n$, suppose a polynomial $g$ of total degree at most
$d$ equals the product of all sign coordinates throughout a set $G$. Every function from $G$
to $\mathbb F_3$ is represented there by a polynomial with individual degrees at most one and
total degree at most $\lfloor(n+d)/2\rfloor$. No agreement or prescribed values off $G$ are
required. Empty $G$ and width zero are allowed; an empty coordinate product is one.

## Sources

- Sanjeev Arora and Boaz Barak, [*Computational Complexity: A Modern Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), 8 January 2007 draft, §13.2, Lemma 13.6 and equation (3), p. 241: with a parity approximant of degree at most $\sqrt n$, the source gives square-free representatives of degree at most $n/2+\sqrt n$ on its agreement set. The bound here balances a monomial with its complementary monomial for an arbitrary degree parameter $d$.
