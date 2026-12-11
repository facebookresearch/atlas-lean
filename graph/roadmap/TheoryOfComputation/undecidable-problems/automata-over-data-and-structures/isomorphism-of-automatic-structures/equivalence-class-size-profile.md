# The class-size profile of an automatic equivalence structure

Let $\mathcal E=(D;E)$ be an automatic equivalence structure: $D$ is a regular language, and $E$ is an equivalence relation recognized by a synchronous two-tape finite automaton. For $x\in D$, write $[x]_E=\{y\in D:xEy\}$. The **class-size profile** of $\mathcal E$ is the function

$$
h_{\mathcal E}:\mathbb N\cup\{\aleph_0\}\longrightarrow\mathbb N\cup\{\aleph_0\},\qquad
h_{\mathcal E}(n)=\bigl|\{B\in D/E:|B|=n\}\bigr|.
$$

It counts classes, not their elements. The argument $\aleph_0$ counts the infinite classes; a value of $\aleph_0$ means that infinitely many distinct classes have the specified size. Since classes are nonempty, $h_{\mathcal E}(0)=0$.

## Depends on

- [Automatic structures and presentations](automatic-structure.md)
- [Equivalence relation](../../../../Order/ordered-sets/equivalence-relation.md)

## Proof depends on

None.

## Sources

- D. Kuske, J. Liu and M. Lohrey, [*The Isomorphism Problem on Classes of Automatic Structures*](https://arxiv.org/abs/1001.2086v1), §3, definition of $h_{\mathcal E}$ (including index $0$). See also their [*The Isomorphism Problem on Classes of Automatic Structures with Transitive Relations*](https://doi.org/10.1090/S0002-9947-2013-05766-2), *Transactions of the American Mathematical Society* 365 (2013), §3, which indexes finite class sizes by positive integers.
