# Chrobak's theorem on unary finite automata

Unary nondeterministic automata have a normal form made of a short tail followed by disjoint cycles, and their determinization costs a blow-up of the order of the exponential of the square root of n log n.

**Theorem (Chrobak, 1986; corrected by To, 2009).** Automata here have one initial state and no $\varepsilon$-transitions; a deterministic finite automaton (DFA) is complete, and the state complexity $\mathrm{sc}(L)$ of a regular language $L \subseteq \{a\}^{\ast}$ is the number of states of its minimal complete DFA. A unary nondeterministic automaton is in *Chrobak normal form* if its states are a path $q_0 \to q_1 \to \dots \to q_t$ (the *tail*, with $q_0$ initial and each $q_i$, $i \lt t$, having the single transition to $q_{i+1}$) together with pairwise disjoint cycles $C_1, \dots, C_k$, where the only nondeterministic state is $q_t$, which has one transition into one state of each cycle, and any states may be final. (i) Every nondeterministic finite automaton with $n$ states over $\{a\}$ is equivalent to one in Chrobak normal form whose tail has $O(n^2)$ states and whose cycles have at most $n$ states in total. In particular, its language is $F \cup \bigcup_{j} \{a^{c_j + d_j i} : i \ge 0\}$ for a finite set $F$ of words of length $O(n^2)$ and arithmetic progressions with offsets $c_j = O(n^2)$ and periods $d_j$ that are lengths of the cycles. (ii) Let $F(n)$ be the maximum of $\mathrm{sc}(L)$ over languages $L \subseteq \{a\}^{\ast}$ accepted by $n$-state nondeterministic automata. Then

$$
F(n) = e^{(1 + o(1))\sqrt{n \ln n}} \quad (n \to \infty).
$$

## Expansion

Part (i). Chrobak's original argument treated the cycles of each strongly connected component (SCC) as if they could be traversed independently between fixed entry and exit states. To (2009, Theorem 1 and Lemma 2) identified a gap in that step — reachability of cycles along an accepting path can be coupled — and repaired the normal-form construction while preserving the exact size bounds. In To's corrected proof, each accepting superpath $\alpha$ (a sequence of visited SCCs) produces arithmetic progressions $a + g\mathbb{N}$ of accepted lengths above an $O(n^2)$ threshold, where $g = \gcd(\alpha)$ is the greatest common divisor of all simple-cycle lengths occurring on $\alpha$. Lemma 2 then partitions the superpaths by their *last* nontrivial SCC $D$. Because $g$ divides $d_D := \gcd\{\text{cycle lengths in } D\} \le |D|$, each progression $a + g\mathbb{N}$ expands identically into the finite union $\bigcup_{j=0}^{d_D / g - 1} (a + j g + d_D \mathbb{N})$ of residue classes modulo $d_D$. Merging all accepting residues assigned to $D$ onto a single deterministic cycle of length $d_D$ (marking every attained residue as final) after a shared deterministic tail of length $O(n^2)$ yields a Chrobak normal form. Since the nontrivial SCCs $D$ are pairwise disjoint, the total number of states in all cycles satisfies $\sum_D d_D \le \sum_D |D| \le n$ (and To repairs Martinez's polynomial-time construction accordingly).

Part (ii), upper bound. Determinizing the normal form yields a DFA with a tail of $O(n^2)$ states followed by one cycle whose length is the least common multiple of the cycle lengths $\ell_1, \dots, \ell_k$ with $\ell_1 + \dots + \ell_k \le n$; this is at most Landau's function $g(n) = \max\{\mathrm{lcm}(\ell_1, \dots, \ell_k) : \ell_1 + \dots + \ell_k \le n\}$, so $F(n) \le O(n^2) + g(n)$. Lower bound. Choose prime powers $\ell_1, \dots, \ell_k$ of distinct primes with $\ell_1 + \dots + \ell_k \le n - 1$ and $\prod \ell_i = g(n - 1)$ (Landau's maximum is attained by such a choice, up to parts equal to $1$, which are omitted). The automaton with an initial state $s$ that is final and has a transition into a state of each of $k$ disjoint cycles of lengths $\ell_i$, each cycle with exactly one final state placed so that the cycle accepts exactly the words $a^j$, $j \ge 1$, with $\ell_i \mid j$, has $1 + \sum \ell_i \le n$ states (the initial branching state is counted) and accepts $\{a^j : \ell_i \mid j \text{ for some } i\}$, a purely periodic language of least period $\prod \ell_i$, whose minimal DFA has $g(n - 1)$ states. Since $\ln g(n) \sim \sqrt{n \ln n}$, both bounds are $e^{(1 + o(1))\sqrt{n \ln n}}$.

Key unstated prerequisites needed before this node is ready for formalization:

- To's superpath progression and last-SCC grouping (To 2009, Theorem 1 and Lemma 2): decomposing accepted lengths above an $O(n^2)$ threshold into progressions $a + g\mathbb{N}$ ($g = \gcd(\alpha)$), expanding each modulo $d_D = \gcd(D)$ of the last nontrivial SCC $D$, and summing $\sum_D d_D \le \sum_D |D| \le n$.
- Landau's function $g(n)$, the fact that it is attained by prime powers of distinct primes, and the asymptotics $\ln g(n) \sim \sqrt{n \ln n}$.
- The subset construction for unary automata and the Myhill–Nerode count of states for an eventually periodic unary language.
- The least period of $\{a^j : \ell_i \mid j \text{ for some } i\}$ for pairwise coprime $\ell_i \ge 2$ is $\prod \ell_i$.

## Depends on

- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Nerode classes bound the number of DFA states](../../automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/card-nerode-class-le-card-state.md)

## Proof depends on

- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Nerode classes bound the number of DFA states](../../automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/card-nerode-class-le-card-state.md)

## Sources

- M. Chrobak, "Finite automata and unary languages", *Theoretical Computer Science* 47 (1986), 149–158, [https://doi.org/10.1016/0304-3975(86)90142-8](https://doi.org/10.1016/0304-3975(86)90142-8) (normal form and the bound on $F(n)$).
- A. W. To, "Unary finite automata vs. arithmetic progressions", *Information Processing Letters* 109(17) (2009), 1010–1014, [https://doi.org/10.1016/j.ipl.2009.06.005](https://doi.org/10.1016/j.ipl.2009.06.005) (main result: the gap in the proof of the normal form and its correction, as stated in the abstract).
