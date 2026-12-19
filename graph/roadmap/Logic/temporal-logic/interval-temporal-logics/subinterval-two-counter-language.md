# Computation-encoding language and interesting infixes for a two-counter automaton

Let $A$ be a deterministic two-counter finite automaton (Minsky machine) with a finite set of states $Q$, an initial state $q_0 \in Q$, a set of final states, and instructions of the form: if the state is $q$, the first counter equals (or does not equal) $0$, and the second counter equals (or does not equal) $0$, then change the state to $q_1$, increase, decrease (only when the instruction tests that counter to be nonzero, so a counter is never decremented below $0$), or leave unchanged the first counter, and increase, decrease (likewise only when the instruction tests that counter to be nonzero), or leave unchanged the second counter, with at most one instruction matching each combination of state and zero/nonzero tests on the two counters.

Let $Q' = \{q' : q \in Q\}$ be a disjoint copy of $Q$, let $B = \{f, f_r, s, s_r\}$, and let $B' = \{f', f'_r, s', s'_r\}$. Define the finite alphabet

$$
\Sigma = Q \cup Q' \cup \{x, x'\} \cup \mathcal{P}(B) \cup \mathcal{P}(B'),
$$

whose elements are classified as follows:

- elements of $Q \cup Q'$ are called *states*;
- $x$ and $x'$ are called *$X$-symbols*;
- symbols in $\mathcal{P}(B) \cup \mathcal{P}(B')$ containing $f$ or $f'$ (respectively, $s$ or $s'$) are called *first* (respectively, *second*) *counters*;
- symbols in $\mathcal{P}(B) \cup \mathcal{P}(B')$ containing $f_r$ or $f'_r$ (respectively, $s_r$ or $s'_r$) are called *first* (respectively, *second*) *shadows*.

In a word $w \in \Sigma^*$, a *subword* means a contiguous sequence of symbols (an infix, prefix, or suffix). A *configuration* of $w$ is a maximal subword of $w$ whose first symbol is a state and which contains exactly one state (called the *state* of the configuration). A configuration is *even* if its state lies in $Q$ and *odd* if its state lies in $Q'$. The *value of the first counter* (respectively, *second counter*) of a configuration is the number of symbols strictly between its state and its first counter (respectively, its second counter). A configuration $C$ *matches the assumption* of an instruction $I$ when the underlying state in $Q$ of $C$ and whether each counter value of $C$ is $0$ or nonzero agree with the guard of $I$ (in particular, every counter decremented by $I$ is nonzero in $C$).

The language $L_A \subseteq \Sigma^*$ consists of all finite words $w$ over $\Sigma$ satisfying the following seven conditions:

- **C1.** The first symbol of $w$ is $q_0$, and the last symbol of $w$ is $q$ or $q'$ for some final state $q$ of $A$.
- **C2.** Even and odd configurations alternate in $w$. Every symbol other than the state and the $X$-symbol in an even configuration is a subset of $B$, and in an odd configuration is a subset of $B'$.
- **C3.** Every configuration except the last (which consists solely of a state) contains exactly one first counter and exactly one second counter.
- **C4.** If $w$ has more than one configuration (equivalently, length at least $2$), then in the first configuration the value of both counters is $0$ (that is, the second symbol of $w$ contains both $f$ and $s$).
- **C5.** The first and last configurations contain no shadows; every other configuration contains exactly one first shadow and exactly one second shadow.
- **C6.** Whenever $C$ and $C_1$ are consecutive configurations in $w$, there is an instruction $I$ of $A$ (unique by determinism) whose assumption $C$ matches (in particular, $I$ decrements no counter that is $0$ in $C$, including when $C_1$ is the last configuration) such that the state of $C_1$ corresponds to the target state of $I$; moreover, when $C_1$ is not the last configuration, for each counter (first or second): if $I$ leaves it unchanged, that counter in $C_1$ coincides with the corresponding shadow in $C_1$; if $I$ decreases it, that counter in $C_1$ is the immediate predecessor of the corresponding shadow in $C_1$; and if $I$ increases it, that counter in $C_1$ is the immediate successor of the corresponding shadow in $C_1$.
- **C7.** Every non-final even configuration contains exactly one $x$, all counters and shadows of that configuration lie to the left of $x$, and each $x$ is immediately followed by a state symbol; the same holds for non-final odd configurations and $x'$.

**Definition (Interesting infix).** Let $w \in L_A$ and let $cvd$ be a subword of $w$ with $c, d \in \Sigma$. Then $cvd$ is an *interesting infix* of $w$ if $v$ contains exactly one $X$-symbol and one of the following holds:

1. $c$ and $d$ are states;
2. $c$ is a first counter and $d$ is a first shadow;
3. $c$ is a second counter and $d$ is a second shadow.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose printed page numbers are used: Section 3.1, pp. 5–7, conditions C1–C7 and Definition 3.1. Six conventions left implicit by the source's text of C1–C7 are made explicit here: $A$ is deterministic (at most one instruction per state and zero/nonzero test pair, matching Minsky machines and the phrasing of C6 on p. 7 and Section 4.1 on p. 15); the instruction format of p. 6 is restricted so that an instruction decreases only a counter that its guard tests to be nonzero; the $X$-symbol is excluded from the subset clause in C2 (as C7 and the example on p. 6 require); C4's counter-zero clause applies when $w$ has more than one configuration (covering $w = q_0$ when $q_0$ is final); C6 requires an enabled instruction matching $C$ whose decrements only act on nonzero counters, including on the last step (as required by Lemma 3.2 and its proof, pp. 7–8) and restricts the counter-shadow comparisons to non-final successors $C_1$ (since C3 and C5 make the last configuration a lone state); and C7 applies to non-final configurations (by C3).
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the unnumbered 10-page authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>): Section III-A, conditions C1–C7 and Definition 1 (which places $x, x'$ inside $B, B'$ and inserts three empty symbols between each $X$-symbol and the following state in C7).
