# Small-depth circuit simulation of a weak alternating oracle machine

Identify each oracle $A \subseteq \{0,1\}^*$ with the family of Boolean variables $(y_z^A)_{z \in \{0,1\}^*}$ defined by $y_z^A = 1$ if and only if $z \in A$. Consider unbounded fan-in Boolean circuits built from AND and OR gates whose inputs are Boolean constants $0$ and $1$, variables $y_z^A$, and negated variables $\bar{y}_z^A$; the *depth* of a circuit is the length of the longest path of gates from an input to the output, and its *size* is the total number of AND and OR gates.

Let $i \ge 1$ and $t \ge 0$ be integers, and let $M$ be a [weak oracle machine](alternating-oracle-machines-and-relativized-ph.md) (with at most two next configurations per step) such that, for every oracle $A \subseteq \{0,1\}^*$, $M^A$ is a $\Sigma_i^{p,A}$ machine whose computation tree on a fixed input $x \in \{0,1\}^*$ has depth at most $t$ (that is, $M^A$ runs in time at most $t$ on $x$). Then there exists an unbounded fan-in Boolean circuit $C$ of depth at most $i$ and size at most $2^t$, depending on $M$ and $x$ (not on $A$) and taking a finite subset of the variables $y_z^A$ (with their negations and constants $0, 1$) as inputs, such that for every oracle $A \subseteq \{0,1\}^*$, $M^A$ accepts $x$ if and only if $C$ outputs $1$ on the input assignment $(y_z^A)$.

## Depends on

- [Alternating oracle machines, relativized polynomial hierarchy, and weak oracle machines](alternating-oracle-machines-and-relativized-ph.md)

## Proof depends on

None.

## Sources

- Johan Håstad, [*Computational Limitations for Small-Depth Circuits*](https://people.kth.se/~johanh/thesis.pdf), author's book manuscript based on his 1986 MIT Ph.D. thesis, §2.2 (unbounded fan-in circuit depth and size, printed pp. 11–12) and §7.1, Lemma 7.2, printed pp. 54–55 (stated there with $M^A$ in the hypothesis and no lower bound on $i$; this page takes $i \ge 1$, the range of the levels on the definitions page, and states explicitly that $M$ is weak for every oracle $A$ and that the time bound $t$ on $x$ holds for every oracle $A$, as used in Håstad's proof on pp. 54–55); published as *Computational Limitations of Small-Depth Circuits*, MIT Press, 1987 (not read; unverified).
- M. Furst, J. Saxe and M. Sipser, "Parity, circuits, and the polynomial-time hierarchy", *Proceedings of the 22nd Annual IEEE Symposium on Foundations of Computer Science (FOCS)*, pp. 260–270, 1981 (not read; unverified), cited in Håstad Chapter 7, printed p. 51, for the connection between relativized complexity and small-depth circuit lower bounds.
