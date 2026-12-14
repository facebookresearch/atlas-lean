# Unary equations for notations recognized by finite automata

For every base and every finite automaton there is a system of equations over sets of numbers whose least solution contains the set of numbers whose reversed base-$k$ notations the automaton accepts.

Fix $k \ge 2$ and the alphabet $\Sigma_k = \{0, 1, \dots, k-1\}$ of $k$-ary digits. A string $w = d_{n-1} \cdots d_1 d_0$ over $\Sigma_k$ denotes the number $(w)_k = \sum_{i=0}^{n-1} d_i k^i$, so that the empty string denotes $0$, and a language $L \subseteq \Sigma_k^*$ denotes the set $(L)_k = \{(w)_k : w \in L\}$ of natural numbers. A *system of equations over sets of numbers* has variables $X_1, \dots, X_n$ ranging over subsets of $\mathbb{N}$ and, for each variable, one equation $X_i = \varphi_i(X_1, \dots, X_n)$ whose right-hand side is built from the variables and the singleton constants $\{m\}$ by union $\cup$, intersection $\cap$ and the addition of sets $S + T = \{m + n : m \in S,\ n \in T\}$. It has a least solution for componentwise inclusion.

**Theorem (Jeż; Theorem 2 of the source).** Let $k \ge 2$ and let $M = (\Sigma_k, Q, q_0, \delta, F)$ be a nondeterministic finite automaton, with $Q$ a finite set of states, $q_0 \in Q$, $F \subseteq Q$ and $\delta : Q \times \Sigma_k \to 2^Q$. Its language $L(M)$ is the set of strings $d_1 \cdots d_n$ over $\Sigma_k$ for which there are states $r_0 = q_0, r_1, \dots, r_n$ with $r_i \in \delta(r_{i-1}, d_i)$ and $r_n \in F$, and $L(M)^R = \{d_n \cdots d_1 : d_1 \cdots d_n \in L(M)\}$ is its reversal. Then there is a system of equations over sets of numbers, using only singleton constants, whose least solution has a component $X = (L(M)^R)_k$.

The source writes the system down explicitly in terms of $k$ and $M$, with variables $X$, $Y_{i,j,q}$ and $Z_{i,j}$ for $1 \le i < k$, $0 \le j < k$ and the states $q$ of $M$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The source gives the system explicitly for $k \ge 9$ and proves that it has the stated least solution by substituting the claimed values into each equation and checking it; it gets uniqueness among sets of positive integers from its Lemma 2 on systems with positive expressions, and the least solution among sets of non-negative integers follows. It then extends the result to the bases $2 \le k \le 8$ through its Lemma 3 on changing the base of the notations between $k$ and a power $k^m$. A good expansion has a page for the uniqueness lemma, a page for the base-change lemma, one for the explicit system with its verification for $k \ge 9$, and one for the reduction of the small bases.

## Sources

- A. Jeż and A. Okhotin, "Conjunctive grammars over a unary alphabet: undecidability and unbounded growth", *Theory of Computing Systems* 46(1), 2010, pp. 27–58, doi:10.1007/s00224-008-9139-5; read in the authors' manuscript of this paper at <https://ii.uni.wroc.pl/~aje/prace/CSR2007.pdf>, in the numbering of that manuscript: Theorem 2 of Section 3 and the discussion that follows it, with Lemmas 2 and 3. The source attributes the theorem to A. Jeż, "Conjunctive grammars can generate non-regular unary languages", *International Journal of Foundations of Computer Science* 19(3), 2008, pp. 597–615 (reference [9] of that paper), and includes its construction for completeness.
