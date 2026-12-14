# Czerwiński–Orlikowski and Leroux–Schmitz: VASS reachability is Ackermann-complete

The reachability problem for vector addition systems, equivalently Petri nets, is Ackermann-complete: it lies at level d+4 of the fast-growing hierarchy in dimension d, and for each k at least three it is hard for level k in dimension 6k.

**Theorem (Czerwiński and Orlikowski, 2021; Leroux and Schmitz, 2019).** A $d$-dimensional vector addition system with states consists of finitely many control states and transitions labelled by vectors in $\mathbb Z^d$, acting on configurations in $Q \times \mathbb N^d$ and enabled only if all counters remain nonnegative. The reachability problem asks, given such a system and two configurations (numbers written in binary), whether the second is reachable from the first. Complexity is measured with Schmitz's fast-growing complexity classes $\mathbf F_\alpha$, closed under the reductions used in that framework (elementary reductions for $\alpha \ge 3$), with $\mathbf F_\omega = \mathrm{ACKERMANN}$. (i) In dimension $d$ the reachability problem is in $\mathbf F_{d+4}$, hence for unrestricted dimension in $\mathbf F_\omega = \mathrm{ACKERMANN}$ (Leroux and Schmitz, 2019). (ii) For each fixed $k \ge 3$, reachability in $6k$-dimensional vector addition systems with states is $\mathbf F_k$-hard under elementary reductions (Czerwiński and Orlikowski, 2021, Theorem 1). (iii) Moreover, the same modular construction applies uniformly when the level $k$ grows with the input (reducing the halting problem for Ackermann-bounded counter machines to VASS reachability in dimension $O(k)$ via an elementary reduction), so unrestricted VASS reachability is uniformly $\mathbf F_\omega = \mathrm{ACKERMANN}$-hard, and together with (i) is $\mathrm{ACKERMANN}$-complete (Czerwiński and Orlikowski, 2021, Theorem 1).

## Expansion

The upper bound analyses the Kosaraju–Lambert–Mayr–Sacerdote decomposition algorithm, bounding the length of its refinement sequences through a ranking of decomposition structures by ordinals below $\omega^{\omega}$ and length theorems for controlled bad sequences. The lower bound constructs modular VASS gadgets (multiplication triples and ratio amplifiers) that weakly compute the fast-growing functions $F_k$, so that reaching a designated target configuration certifies that exact large counter values were produced. Because the gadget assembly is uniform in $k$ and uses $6k$ counters for level $k$, it yields both fixed-dimension $\mathbf F_k$-hardness for every $k \ge 3$ and, when $k$ is taken as part of the input, uniform $\mathbf F_\omega = \mathrm{ACKERMANN}$-hardness (which does not follow merely from a non-uniform family of fixed-$k$ reductions).

Key unstated prerequisites needed before this node is ready for formalization:

- Fast-growing complexity classes $\mathbf F_\alpha$ and their reductions
- The KLMST decomposition algorithm and controlled bad sequences
- Weak computation of fast-growing functions by vector addition systems

## Depends on

- [Vector addition systems](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/vector-addition-systems.md)

## Proof depends on

- [Reachability in Petri nets is decidable](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/reachability-is-decidable.md)

## Sources

- W. Czerwiński and Ł. Orlikowski, "Reachability in vector addition systems is Ackermann-complete", in *Proceedings of the 62nd Annual IEEE Symposium on Foundations of Computer Science* (2021), 1229–1240, [doi:10.1109/FOCS52979.2021.00120](https://doi.org/10.1109/FOCS52979.2021.00120) (Theorem 1).
- J. Leroux and S. Schmitz, "Reachability in vector addition systems is primitive-recursive in fixed dimension", in *Proceedings of the 34th Annual ACM/IEEE Symposium on Logic in Computer Science* (2019), [doi:10.1109/LICS.2019.8785796](https://doi.org/10.1109/LICS.2019.8785796) (main theorem).
