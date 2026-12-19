# Infinite computation-encoding language and nice words for a two-counter automaton

Let $A$ be a deterministic two-counter automaton with initial state $q_0$ and a single final (accepting) state $q_f$ such that every configuration with state $q \neq q_f$ has a unique enabled instruction (so its unique run from $(q_0, 0, 0)$ either reaches $q_f$ in finitely many steps or runs forever without reaching $q_f$), and let $\Sigma$, states, $X$-symbols, counters, shadows, configurations, and interesting infixes be as in the [computation-encoding language](subinterval-two-counter-language.md) of $A$.

**Definition (Safety automaton on infinite words).** A finite-state automaton on infinite words over $\Sigma$ with a *safety accepting condition* consists of a finite state set $\mathcal{Q}$, an initial state $q^0 \in \mathcal{Q}$, a transition relation $\delta \subseteq \mathcal{Q} \times \Sigma \times \mathcal{Q}$, and a set of *rejecting* states $\mathcal{R} \subseteq \mathcal{Q}$. An infinite run on an infinite word $w \in \Sigma^\omega$ is accepting if and only if it visits no state in $\mathcal{R}$.

**Definition (Infinite computation-encoding language $L_A^d$).** The language $L_A^d \subseteq \Sigma^\omega$ consists of all infinite words $w$ over $\Sigma$ that satisfy conditions C1–C7 of $L_A$ omitting the clauses of C1, C3, and C5 that concern a final configuration (and with no occurrence of $q_f$ or $q'_f$), together with the additional condition:

- **C8.** The third symbol of $w$ is its first $X$-symbol.

An *interesting infix* of $w \in L_A^d$ is a finite subword $cvd$ ($c, d \in \Sigma$) of $w$ such that $v$ contains exactly one $X$-symbol and either $c, d$ are states, $c$ is a first counter and $d$ is a first shadow, or $c$ is a second counter and $d$ is a second shadow.

**Definition (Nice infinite word).** An infinite word $w \in L_A^d$ is *nice* if for every pair $v, u$ of interesting infixes of $w$ such that $v$ begins earlier in $w$ than $u$, if $k$ is the number of $X$-symbols in $w$ between the left endpoint of $v$ and the left endpoint of $u$, then

$$
|v| + k = |u|,
$$

where $|v|$ and $|u|$ denote the lengths of the subwords $v$ and $u$.

## Depends on

- [Computation-encoding language and interesting infixes for a two-counter automaton](subinterval-two-counter-language.md)

## Proof depends on

None.

## Sources

- Jerzy Marcinkowski and Jakub Michaliszyn, "The Undecidability of the Logic of Subintervals", *Fundamenta Informaticae* 131(2):217–240, 2014, <https://doi.org/10.3233/FI-2014-1011> (not read; unverified); read as the authors' copy, dated 21 May 2013 (<https://ii.uni.wroc.pl/~jmi/papers/fi13.pdf>), whose printed page numbers are used: Section 4.1, p. 15 (safety accepting condition, $L_A^d$, condition C8, and Definition 4.1), and Example 4.3, p. 16. Determinism (inherited from $L_A$, so every non-final configuration has a unique enabled instruction) and the clause excluding $q_f$ and $q'_f$ are made explicit here; the source leaves them implicit (and conditions C2, C4, and C6 inherit the disclosed conventions of $L_A$).
- Jerzy Marcinkowski and Jakub Michaliszyn, "The Ultimate Undecidability Result for the Halpern–Shoham Logic", in *2011 IEEE 26th Annual Symposium on Logic in Computer Science (LICS 2011)*, IEEE, 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21> (not read; unverified); read as the unnumbered 10-page authors' copy, dated 28 March 2011 (<https://ii.uni.wroc.pl/~jmi/papers/d.pdf>): Section IV-A (safety accepting condition, $L_A^d$, and Definition 3; C8 there places the first $X$-symbol at the sixth position because of the three-empty-symbols convention in C7).
