# Fair CTL model checking

Let $M$ be a labelled transition system with finitely many states, $F_1, \dots, F_k$ finitely many sets of states
($k = 0$ allowed), and $G$ a set of states, such as the states satisfying a formula $\varphi$. A run is an infinite
sequence of states $s_0, s_1, \dots$ with a transition from each $s_i$ to $s_{i+1}$; it is *fair* if it visits every
$F_i$ infinitely often. Then $s \models \mathbf{E}_f\mathbf{G}\, G$, that is, some fair run starting at $s$ stays in
$G$ forever, $s_0 = s$ included, if and only if $s \in G$ and, in the subgraph of $M$ induced by $G$, $s$ can reach a
strongly connected component (its states are mutually reachable, by paths of length $0$ included) that contains an
edge of the induced subgraph between two of its states (a single state counts when it has a self-loop) and meets every
$F_i$.

## Sources

- E. M. Clarke, O. Grumberg and D. A. Peled, *Model Checking*, MIT Press, 1999
- C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008, Section 6.5
- J.-P. Katoen, *Model Checking*, Lecture 14: Fairness, RWTH Aachen University, 2019, slides 37, 39–41 and 48: "Some useful results", "Fair path existence", "∃□a under unconditional fairness" and the complexity of fair CTL model checking, <https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019-lecture14-slides.pdf>
