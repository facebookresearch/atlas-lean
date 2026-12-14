# Class memory automata

Let $\Sigma$ be a finite alphabet and $D$ an infinite set of data values. A *class memory automaton* (CMA) $A$ is a tuple
$\langle Q, \Sigma, q_I, \delta, F_L, F_G \rangle$, where $Q$ is a finite set of states, $q_I \in Q$ is the initial
state, $F_G \subseteq F_L \subseteq Q$ are the globally and locally accepting states, and
$\delta : Q \times \Sigma \times Q_\bot \to \mathcal P(Q)$ is the transition map, with
$Q_\bot = Q \cup \{\bot\}$. A *class memory function* is a map $f : D \to Q_\bot$ for which
$f(d) \ne \bot$ at only finitely many $d \in D$.

A configuration is a pair $(q,f)$. The initial configuration is $(q_I,f_0)$, where $f_0(d)=\bot$ for every $d$.
On input $(a,d) \in \Sigma \times D$, the automaton may move from $(q,f)$ to $(q',f[d\mapsto q'])$ exactly when
$q' \in \delta(q,a,f(d))$. A run accepts when its final configuration $(q,f)$ has $q \in F_G$ and
$f(d) \in F_L \cup \{\bot\}$ for every $d \in D$. The language $L(A)\subseteq(\Sigma\times D)^*$ is the set of
data words on which $A$ has an accepting run.

## Depends on

- [Register automata on data words](register-automata-on-data-words.md)

## Proof depends on

None.

## Sources

- Henrik Björklund and Thomas Schwentick, "On notions of regularity for data languages", *Theoretical Computer Science* 411(4–5):702–715, 2010, doi:[10.1016/j.tcs.2009.10.009](https://doi.org/10.1016/j.tcs.2009.10.009), Definition 3.1.
- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015, doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14). Read in arXiv:1409.1136v2 ([arXiv](https://arxiv.org/abs/1409.1136v2)), Section 2 ("Class Memory Automata and Data Automata").
