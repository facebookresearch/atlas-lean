# Razborov's method of approximations: monotone circuits need at least the distance from a legitimate lattice

Let $X$ be a finite set of variables, $f : \{0, 1\}^X \to \{0, 1\}$ a monotone Boolean function, and $\mathfrak M$ a [legitimate lattice](monotone-families-legitimate-lattices-and-the-distance-of-a-function.md) of monotone families on $X$. Then every monotone circuit computing $f$ has at least $\rho(f, \mathfrak M)$ gates. Here a *monotone circuit* is a circuit whose gates are fan-in-two AND and OR gates and whose inputs are the variables and the constants $0$ and $1$; its size is the number of its AND and OR gates.

## Remarks

The source's claims beyond the statement above. Jukna writes: "The proof of the following theorem is by easy induction on the number of gates, and we leave it as an exercise." (Section 9.10, p. 275), and "If we take $\mathfrak M$ to be a trivial lattice consisting of all monotone families, then $\rho(f, \mathfrak M) = 0$ for any monotone boolean function." (ibid.).

## Depends on

- [Legitimate lattices and the distance of a monotone function](monotone-families-legitimate-lattices-and-the-distance-of-a-function.md)

## Sources

- S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Algorithms and Combinatorics 27, Springer (2012), doi:10.1007/978-3-642-24508-4; read in the author copy of Chapter 9, <https://web.vu.lt/mif/s.jukna/boolean/Chapter9.pdf>: Chapter 9, introduction (monotone circuits with fan-in-two AND and OR gates), and Section 9.10, Theorem 9.30, p. 275, with the reading of a monotone circuit as operations on the families $A(x)$, $A(1)$ and $A(0)$ on p. 274.
