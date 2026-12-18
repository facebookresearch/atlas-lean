# Inclusion of open sets is definable on their arithmetic codes

Let $(X,\beta,K)$ be analytically locally compact. For a function $p:\mathbb N\to\mathbb N$, put $\tau(p)=\bigcup_{i\in\mathbb N}\beta_{p(i)}$. Regard $p$ as a set of natural numbers by encoding its graph with the pairing function specified by $2\langle i,j\rangle=(i+j)(i+j+1)+2j$. The map $\tau$ is onto the open subsets of $X$, and inclusion of the represented opens is definable without parameters in second-order arithmetic on these function codes. In fact, for any two such functions $p,q$, the test is

$$
\tau(p)\subseteq\tau(q)
\quad\Longleftrightarrow\quad
\forall j\in\mathbb N\,\left[
  \left(\exists m\in\mathbb N\; K_j\subseteq\bigcup_{i=0}^{m}\beta_{p(i)}\right)
  \Longrightarrow
  \left(\exists r\in\mathbb N\; K_j\subseteq\bigcup_{i=0}^{r}\beta_{q(i)}\right)
\right].
$$

Each finite-union test on the right uses the finite-cover relation of $(X,\beta,K)$, with the finite set of indices taken from the indicated prefix.

## Depends on

- [Analytically locally compact spaces](analytically-locally-compact-space.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

None.

## Sources

- O. Kudinov and V. Selivanov, "First Order Theories of Some Lattices of Open Sets", Logical Methods in Computer Science 13(3), paper 16 (2017), doi:10.23638/LMCS-13(3:16)2017, arXiv:1705.04564v3, Section 3.1, proof of Proposition 3.1, p. 7.
