# The class-size profile of a countable equivalence structure

Let $D$ be a finite or countably infinite set and $E$ an equivalence relation on $D$. Write $\mathcal E=(D;E)$, $[x]_E=\{y\in D:xEy\}$ for the class of $x\in D$, and $D/E$ for the set of these classes. The **class-size profile** of $\mathcal E$ is the function

$$
h_{\mathcal E}:\mathbb N\cup\{\aleph_0\}\longrightarrow\mathbb N\cup\{\aleph_0\},\qquad
h_{\mathcal E}(n)=\bigl|\{B\in D/E:|B|=n\}\bigr|.
$$

It counts classes, not their elements. The argument $\aleph_0$ counts the infinite classes; a value of $\aleph_0$ means that infinitely many distinct classes have the specified size. Since classes are nonempty, $h_{\mathcal E}(0)=0$.

## Depends on

- [Equivalence relation](../../../../Order/ordered-sets/equivalence-relation.md)
- [Quotient set: the set of equivalence classes](../../../../SetTheory/sets-functions-relations/quotient-set.md)

## Proof depends on

None.

## Sources

- M. Ganardi and B. Khoussainov, [*Automatic Equivalence Structures of Polynomial Growth*](https://doi.org/10.4230/LIPIcs.CSL.2020.21), CSL 2020, §1, equation (1), and the opening of §2: finite and infinite class sizes on a countable domain.
- D. Kuske, J. Liu and M. Lohrey, [*The Isomorphism Problem on Classes of Automatic Structures*](https://arxiv.org/abs/1001.2086v1), §3, definition of $h_{\mathcal E}$ (including index $0$). See also their [*The Isomorphism Problem on Classes of Automatic Structures with Transitive Relations*](https://doi.org/10.1090/S0002-9947-2013-05766-2), *Transactions of the American Mathematical Society* 365 (2013), §3, which indexes finite class sizes by positive integers.
