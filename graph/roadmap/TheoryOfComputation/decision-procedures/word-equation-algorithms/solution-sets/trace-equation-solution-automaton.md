# The trace-equation solution automaton

A finite automaton of bounded extended equations, with transitions labelled in the decompression direction, recognizes the endomorphisms used to describe every solution of a constrained trace equation.

Fix the finite resource set $\mathcal R$, treated as having constant size, and a normalized initial trace $W_{\mathrm{init}}$ of input size $n$. Choose a constant alphabet $C\supseteq A$ of size $\kappa n$ and a variable alphabet $\Omega$ with $|\Omega|\le |C|$. A state is an extended equation

$$
V=(W,B,\mathcal X,\rho,\theta,\mu),
$$

where $A\subseteq B\subseteq C$, $\mathcal X\subseteq\Omega$, and the conference paper assigns the lexicographically ordered weight

$$
\lVert V\rVert=(|W|,\omega,\omega',|\theta|,|B|),
\qquad
\omega=\sum_{a\in B}(|\mathcal R|-|\rho(a)|)\,|W|_a,
\qquad
\omega'=|W|-|\{a\in B:|W|_a\ge 1\}|.
$$

Here $|W|_a$ is the number of occurrences of $a$ in $W$. The automaton contains only states with

$$
\lVert V\rVert_\infty=\max\{|W|,\omega,\omega',|\theta|,|B|\}\le \kappa'n.
$$

The constants $\kappa$ and $\kappa'$ depend only on $\mathcal R$ and are chosen large enough for the completeness argument. The initial state is the extended equation of $W_{\mathrm{init}}$. A final state has no variables, satisfies $W=\bar W$, and begins with $\#c_1\#\cdots\#c_k\#$ for distinguished constants $c_1,\ldots,c_k\in C$.

There are two kinds of transition from $V$ to $V'$.

- A substitution transition is defined by a morphism $\tau$ with $W'=\tau(W)$ and $B'=B$. For every variable $X$, either $\tau(X)$ is empty or $\tau(X)\in\mathcal X^*B^+\mathcal X^*$, so the transition removes a variable or pops at least one constant from it. Its associated label is the identity on constants.
- A compression transition is labelled by an $A$-morphism $h$ in the opposite direction, with $W=h(W')$ and with resources and constraints preserved. A label such as $h(c)=ab$ records decompression of the constant $c$ that replaced the factor $ab$. Such transitions introduce no self-involuting constant and never compress $\#$; except for the last transition into a final state, the retained compression transitions strictly decrease the state weight.

The initial state has no incoming transition and final states have no outgoing transition. Removing states that lie on no accepting path makes the automaton trim. Its accepted rational set consists of the composites of the transition labels along accepting paths.

## Depends on

- [The initial trace encodes a constrained trace equation](initial-trace-encodes-a-constrained-trace-equation.md)
- [Trace equations with recognizable constraints](trace-equations-with-constraints.md)

## Proof depends on

None.

## Sources

- Volker Diekert, Artur Jeż, Manfred Kufleitner, "Solutions of Word Equations over Partially Commutative Structures", ICALP 2016, LIPIcs 55, Article 127 (2016), https://doi.org/10.4230/LIPIcs.ICALP.2016.127, Section 4.1 ("The automaton")
- Volker Diekert, Artur Jeż, Manfred Kufleitner, Alexander Thumm, "Solutions of word equations over partially commutative structures", International Journal of Algebra and Computation (2026), https://doi.org/10.1142/S0218196726500402; read as arXiv:1603.02966v4, https://arxiv.org/abs/1603.02966v4, Sections 7--8 and the construction of the finite trim automaton in Section 15
