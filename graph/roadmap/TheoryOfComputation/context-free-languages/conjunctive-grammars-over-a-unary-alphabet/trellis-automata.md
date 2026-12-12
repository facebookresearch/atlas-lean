# Trellis automata

A trellis automaton computes a state at each node of a triangular array over its input string, and accepts when the top node's state is final.

A *trellis automaton* is a quintuple $M = (\Sigma, Q, I, \delta, F)$ in which $\Sigma$ is a finite input alphabet, $Q$ is a finite nonempty set of states, $I : \Sigma \to Q$ sets the initial states, $\delta : Q \times Q \to Q$ is the transition function and $F \subseteq Q$ is the set of final states.

On an input string $a_1 \cdots a_n$ of length $n \ge 1$ it uses a triangular array of $n(n+1)/2$ nodes. The $n$ nodes of the bottom row take the values $I(a_1), \dots, I(a_n)$, and every other node takes the value $\delta(q, q')$ of its two predecessors in the row below, with $q$ the value of the left one and $q'$ the value of the right one. The string is accepted exactly when the topmost node takes a value in $F$.

Formally, extend $\delta$ to nonempty strings of states by $\delta(q) = q$ and

$$
\delta(q_1, \dots, q_n) = \delta\bigl(\delta(q_1, \dots, q_{n-1}),\, \delta(q_2, \dots, q_n)\bigr) \qquad (n \ge 2),
$$

and extend $I$ to a homomorphism $I : \Sigma^* \to Q^*$. For $q \in Q$ put $L_M(q) = \{w \in \Sigma^+ : \delta(I(w)) = q\}$. The language of $M$ is $L(M) = \bigcup_{q \in F} L_M(q) \subseteq \Sigma^+$.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Jeż and A. Okhotin, "Conjunctive grammars over a unary alphabet: undecidability and unbounded growth", *Theory of Computing Systems* 46(1), 2010, pp. 27–58, doi:10.1007/s00224-008-9139-5; read in the authors' manuscript of this paper at <https://ii.uni.wroc.pl/~aje/prace/CSR2007.pdf>, in the numbering of that manuscript: Definition 5 of Section 2.
