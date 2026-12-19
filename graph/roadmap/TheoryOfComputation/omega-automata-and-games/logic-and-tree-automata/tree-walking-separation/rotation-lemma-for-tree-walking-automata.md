# Rotation lemma for deterministic tree-walking automata

Let $\Sigma$ be a finite ranked alphabet containing a binary letter $a$ and a nullary letter $c$. If a deterministic tree-walking automaton recognizes $L$ over $\Sigma$, there is a two-port term $t$ using only $a,c$ and the ports such that the two ternary terms

$$
t\bigl(t(*,*),*\bigr) \qquad\text{and}\qquad t\bigl(*,t(*,*)\bigr)
$$

are $L$-equivalent. In other words, use the same three ground $\Sigma$-trees to fill the ports of each term from left to right, and put the resulting tree in the same one-port $\Sigma$-context. The automaton accepts one resulting tree exactly when it accepts the other. The same $t$ must work for every context and every choice of the three fillings.

## Depends on

- [Deterministic tree-walking automata](deterministic-tree-walking-automata.md)
- [Ranked tree terms and their ports](ranked-tree-terms-with-ports.md)
- [Equivalence of terms in a tree language](tree-language-term-equivalence.md)

## Proof depends on

- [Port behavior in the pattern proof of rotation](port-behavior-in-the-rotation-proof.md)

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), Lemma 3.2 and footnote 1, for unrestricted contexts and fillings.
- M. Bojańczyk and T. Colcombet, [“Tree-walking automata cannot be determinized”](https://doi.org/10.1016/j.tcs.2005.10.031), *Theoretical Computer Science* 350 (2006), 164–173, Lemma 18, for equivalence of the two rotation patterns in the authors' port model.
