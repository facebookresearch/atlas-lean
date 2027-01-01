# Bokov's Kripke model for a program and start configuration

Fix a finite deterministic two-register Minsky program $\mathcal M$ with nonnegative integer state labels, and a start configuration $c_0$. A configuration is a triple $(s,m,n)$ of nonnegative integers, giving the state and register values. Write $c\leadsto d$ for reachability by finitely many steps, including zero. Write $[c]$ for the class of $c$ under mutual reachability, so that $[c]=[d]$ exactly when $c\leadsto d$ and $d\leadsto c$. Call a class reachable if $c_0\leadsto c$ for a representative $c$; mutual reachability makes this independent of the representative.

The worlds are distinct symbols $a_i^j,b_i^j$ for integers $i\ge-5$ and $j\in\{0,1,2\}$, together with one distinct symbol $e_\alpha$ for each reachable class $\alpha$. The accessibility order $\le_R$ is the reflexive and transitive closure of the following directed edges. In the list, $u\to\{v_1,\ldots,v_k\}$ means one edge from $u$ to each listed world.

$$
\begin{array}{ll}
a_{-4}^j\to\{a_{-5}^j\},\quad b_{-4}^j\to\{a_{-5}^j,b_{-5}^j\} & (j=0,1,2),\\
a_{-3}^j\to\{a_{-4}^j,b_{-5}^j\},\quad b_{-3}^j\to\{a_{-4}^j,b_{-4}^j\} & (j=0,1,2),\\
a_i^0\to\{a_{i-1}^0,b_{i-2}^0\},\quad b_i^0\to\{a_{i-1}^0,b_{i-1}^0\} & (i\ge-2),\\
a_{-2}^1\to\{a_{-3}^1,b_{-4}^1\},\quad b_{-2}^1\to\{a_0^0,b_{-3}^1\}, & \\
a_{-2}^2\to\{a_{-3}^2,b_{-4}^2\},\quad b_{-2}^2\to\{b_0^0,b_{-3}^2\}, & \\
a_i^j\to\{a_{i-1}^j,b_{i-2}^j\},\quad b_i^j\to\{a_{i-2}^j,b_{i-1}^j\} & (i\ge-1,\ j=1,2).
\end{array}
$$

For each configuration $c=(s,m,n)$ in a reachable class, include edges from $e_{[c]}$ to $a_{3s+1}^0,b_{3s+1}^0,a_m^1,b_m^1,a_n^2,b_n^2$. For the frame test here there are no edges between distinct configuration worlds. The refutation property for this frame remains to be checked; the reachability relation between configurations is not itself an accessibility clause.

For comparison, the reachability variant also adds an edge from $e_{[c]}$ to $e_{[d]}$ whenever both classes are reachable and $c\leadsto d$, before taking reflexive transitive closure. Neither variant is asserted to give the required refutations.

On this frame, use the language on three distinct variables $(x_0,x_1,x_2)=(r,p,q)$. For $j\in\{0,1,2\}$ define the valuation of $x_j$ to be the complement of the union of the two downsets of $a_{-4}^j$ and $b_{-5}^j$, where the downset of $v$ is $\{w:w\le_R v\}$.

## Depends on

- [Kripke models for intuitionistic propositional logic](../intuitionistic-propositional-logic/kripke-models-for-ipc.md)
- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)

## Proof depends on

None.

## Sources

- Grigoriy V. Bokov, "On the number of variables in undecidable superintuitionistic propositional calculi", Logic Journal of the IGPL 24(5):774–791 (2016), doi:10.1093/jigpal/jzw018; arXiv:1504.03358v2, Section 3.3, pp. 6–7, before Lemma 3.3.
